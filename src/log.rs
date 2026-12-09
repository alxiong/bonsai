//! The address log of check A2 in `fv/plans/address-uniqueness.md`. Only test builds have it.
//!
//! Every hash call of a key passes a hook that reports it here: F, H, T, the digit hash and the
//! message digest through the hooks of `src/trace.rs`, the signer's counter search from
//! `SigningKey::wots_sign`, the parameter hash and the three keyed BLAKE2b derivations (secret
//! seeds, randomizer, derived sibling) from `src/sign.rs`. While [`Log::record`] runs, each call
//! on the calling thread is added to the log. Calls on other threads, and calls outside `record`,
//! are not. [`Log::check`] then checks the invariants of A2 over everything recorded.
//!
//! The hooks of the message digest, the counter search and the secret seeds also pass their
//! values to the constant-time check of `src/ctgrind.rs`, which does nothing unless one of its
//! tests runs on the calling thread.
//!
//! The log keeps, for each call, its oracle (the role it plays), its address or keyed input, a
//! fingerprint of its payload, the address each payload node enters at and the length of its
//! input. For the digit hash it keeps the
//! address, the signed node, the counter and, for the signer's tries, whether the counter
//! qualified. It keeps the full input of every BLAKE2b call. F, H and the digit hash are the only
//! BLAKE2s-256 calls, and their inputs are told apart by length (section 3 of `docs/spec.md`), so
//! the log keeps only their lengths.
//!
//! A log made by [`Log::transcribing`] also passes every call, in call order, to a
//! [`Transcript`] as the [`Point`] it evaluates: the primitive, its key and its exact input, as
//! `Point` of `fv/Surface/Spec/Hash.lean` has them. Check A4 compares this transcript with the
//! calls of the Lean specification (`src/uniqueness/differential.rs`).
#![cfg_attr(not(feature = "sign"), allow(dead_code))]

use crate::hash::{inner_hash, Address, Kind, Node, Position};
use crate::params::{
    DIGEST_LABEL, HEIGHTS, MESSAGE_LABEL, N, PUBLIC_KEY_BYTES, WOTS_COUNTER_BYTES, WOTS_LABEL,
};
use blake2::{digest::Mac, Blake2b512, Blake2bMac512, Blake2s256, Digest};
use core::cell::RefCell;
use std::{
    boxed::Box,
    collections::{hash_map::Entry, BTreeMap, BTreeSet, HashMap},
    format,
    hash::{DefaultHasher, Hasher},
    string::String,
    vec::Vec,
};

/// The role of a hash call: the oracle it queries in the security proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Oracle {
    /// F: chain steps, FORS leaves, one-time and FORS secrets.
    F,
    /// H: hypertree and FORS parents.
    H,
    /// T: FORS roots to the FORS public key, chain ends to a one-time public key.
    T,
    /// The digit hash G.
    Digits,
    /// The first message-digest stage I.
    Message,
    /// The message digest D.
    Digest,
    /// The hash of the parameter block.
    Parameters,
    /// SK.seed and SK.prf, keyed by the 40-byte secret.
    Seeds,
    /// The randomizer, keyed by SK.prf.
    Randomizer,
    /// A regular key's derived right sibling, keyed by SK.prf.
    Sibling,
}

/// A BLAKE2 primitive of the specification, named as the constructors of `Point` in
/// `fv/Surface/Spec/Hash.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Primitive {
    /// BLAKE2s-256: F, H and the digit hash.
    Blake2s,
    /// Unkeyed BLAKE2b-512: T, the message digest and the parameter hash.
    Blake2b,
    /// BLAKE2b-512 with a 40-byte key: the secret seeds.
    Blake2bKey40,
    /// BLAKE2b-512 with a 20-byte key, SK.prf: the randomizer and derived siblings.
    Blake2bKey20,
}

impl Primitive {
    /// The name of the constructor of `Point`.
    pub(crate) fn name(self) -> &'static str {
        match self {
            Primitive::Blake2s => "blake2s",
            Primitive::Blake2b => "blake2b",
            Primitive::Blake2bKey40 => "blake2bKey40",
            Primitive::Blake2bKey20 => "blake2bKey20",
        }
    }
}

/// One evaluation of a primitive: the primitive, its key (empty for the unkeyed ones) and the
/// exact input bytes.
pub(crate) struct Point<'a> {
    pub primitive: Primitive,
    pub key: &'a [u8],
    pub input: &'a [u8],
}

/// Receives every recorded call, in call order.
pub(crate) type Transcript = Box<dyn FnMut(Point<'_>)>;

/// A role: an oracle, and for T also the address type, since T has one input length for the
/// FORS roots and one for the chain ends.
type Role = (Oracle, Option<u8>);

/// The input length that section 3 of `docs/spec.md` gives each role, not counting the bytes of
/// the caller's message. `None` for a T call at a type that T does not use.
fn specified_length((oracle, kind): Role) -> Option<usize> {
    Some(match oracle {
        Oracle::F => 106,
        Oracle::H => 126,
        Oracle::T => match kind {
            Some(4) => 510,
            Some(1) => 1210,
            _ => return None,
        },
        Oracle::Digits => 86,
        Oracle::Message => 80,
        Oracle::Digest => 128,
        Oracle::Parameters => 182,
        Oracle::Seeds => 85,
        Oracle::Randomizer => 44,
        Oracle::Sibling => 69,
    })
}

/// The address types each oracle uses, by the table of section 3 of `docs/spec.md`, and which of
/// the words (a, b, c) may be nonzero at that type. Unused words are zero.
fn address_words(oracle: Oracle, kind: u8) -> Option<[bool; 3]> {
    Some(match (oracle, kind) {
        // Chain step (leaf, chain, step).
        (Oracle::F, 0) => [true, true, true],
        // FORS leaf (hypertree leaf, 0, index): height zero.
        (Oracle::F, 3) => [true, false, true],
        // One-time secret (leaf, chain, 0).
        (Oracle::F, 5) => [true, true, false],
        // FORS secret (hypertree leaf, 0, index).
        (Oracle::F, 6) => [true, false, true],
        // Hypertree parent (0, height, index).
        (Oracle::H, 2) => [false, true, true],
        // FORS parent (hypertree leaf, height, index).
        (Oracle::H, 3) => [true, true, true],
        // Chain ends and FORS roots (leaf, 0, 0).
        (Oracle::T, 1 | 4) => [true, false, false],
        // The digit hash (leaf, 0, 0).
        (Oracle::Digits, 0) => [true, false, false],
        // A derived sibling (0, height, 1).
        (Oracle::Sibling, 2) => [false, true, true],
        _ => return None,
    })
}

/// A BLAKE2 function: unkeyed BLAKE2b-512, or BLAKE2b-512 with a given key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Function {
    Blake2b512,
    KeyedBlake2b512(Vec<u8>),
}

/// One digit hash: of the signer's counter search when `qualified` is present, otherwise of
/// verification, which evaluates the released counter.
struct DigitCall {
    address: Address,
    node: Node,
    counter: u32,
    /// Whether the counter gave a clear leading bit and the required digit sum.
    qualified: Option<bool>,
}

/// Messages kept per run. The count of violations is always exact.
const KEPT_VIOLATIONS: usize = 64;

/// Every hash call recorded so far. See the module documentation.
#[derive(Default)]
pub(crate) struct Log {
    /// The public seed of the first call that hashes one. Every call must use the same.
    seed: Option<Node>,
    /// A fingerprint of the payload at each address of F, H and T.
    payloads: HashMap<(Oracle, Address), u64>,
    /// Every node that enters F, H, T or the digit hash, with the oracle and address it enters
    /// at. The secret seed, which F hashes at every secret address, is kept apart.
    consumers: HashMap<Node, (Oracle, Address)>,
    /// The node that F hashes at the secret types 5 and 6.
    secret_seed: Option<Node>,
    /// The oracle of every BLAKE2b input, by function and input.
    blake2b: HashMap<(Function, Vec<u8>), Oracle>,
    /// The input lengths of each role, less the caller's message bytes.
    lengths: BTreeMap<Role, BTreeSet<usize>>,
    /// Every digit hash, in call order.
    digits: Vec<DigitCall>,
    /// The address of every derived sibling.
    siblings: BTreeSet<Address>,
    /// Calls of each oracle, recomputations included.
    calls: BTreeMap<Oracle, u64>,
    violations: Vec<String>,
    violation_count: usize,
    /// Where every recorded call goes, if anywhere.
    transcript: Option<Transcript>,
}

/// What [`Log::check`] found.
pub(crate) struct Report {
    /// The first violations found, and how many there were.
    pub violations: Vec<String>,
    pub violation_count: usize,
    /// Calls of each oracle, recomputations included.
    pub calls: BTreeMap<Oracle, u64>,
    /// One-time keys whose counter search ran.
    pub one_time_keys: usize,
    /// One-time keys whose counter search ran in more than one signature.
    pub shared_one_time_keys: usize,
    /// Digit hashes of verification, each checked against the counter the search accepted.
    pub released_counters: usize,
}

std::thread_local! {
    static RECORDING: RefCell<Option<Log>> = const { RefCell::new(None) };
}

impl Log {
    /// An empty log that also passes every call it records to `transcript`.
    pub(crate) fn transcribing(transcript: Transcript) -> Self {
        Log {
            transcript: Some(transcript),
            ..Log::default()
        }
    }

    /// Passes a call to the transcript: `primitive` keyed by `key` on the concatenation of
    /// `input`.
    fn point(&mut self, primitive: Primitive, key: &[u8], input: &[&[u8]]) {
        if let Some(transcript) = self.transcript.as_mut() {
            transcript(Point {
                primitive,
                key,
                input: &input.concat(),
            });
        }
    }

    /// Runs `run` and adds every hash call it makes on this thread to the log.
    pub(crate) fn record<R>(&mut self, run: impl FnOnce() -> R) -> R {
        let log = core::mem::take(self);
        RECORDING.with(|recording| {
            assert!(recording.replace(Some(log)).is_none(), "already recording");
        });
        let result = run();
        *self = RECORDING
            .with(|recording| recording.take())
            .expect("still recording");
        result
    }

    fn violation(&mut self, message: String) {
        self.violation_count += 1;
        if self.violations.len() < KEPT_VIOLATIONS {
            self.violations.push(message);
        }
    }

    /// Every call within one key hashes that key's public seed.
    fn seed(&mut self, seed: &[u8]) {
        let seed: Node = seed.try_into().expect("a public seed is one node");
        match self.seed {
            None => self.seed = Some(seed),
            Some(first) if first != seed => {
                self.violation(format!("public seed {seed:02x?} after {first:02x?}"))
            }
            Some(_) => {}
        }
    }

    fn role(&mut self, role: Role, length: usize) {
        *self.calls.entry(role.0).or_default() += 1;
        self.lengths.entry(role).or_default().insert(length);
    }

    /// Checks that `oracle` uses the type of `address`, and only the words that type uses.
    fn address(&mut self, oracle: Oracle, address: &Address) {
        let kind = address[9];
        let words: [u32; 3] = core::array::from_fn(|i| {
            u32::from_be_bytes(address[10 + 4 * i..][..4].try_into().unwrap())
        });
        match address_words(oracle, kind) {
            None => self.violation(format!("{oracle:?} at address type {kind}: {address:02x?}")),
            Some(used) => {
                if (0..3).any(|word| !used[word] && words[word] != 0) {
                    self.violation(format!(
                        "{oracle:?} at type {kind} with an unused word set: {address:02x?}"
                    ));
                }
            }
        }
        if usize::from(address[0]) >= HEIGHTS.len() {
            self.violation(format!(
                "{oracle:?} at layer {}: {address:02x?}",
                address[0]
            ));
        }
    }

    /// Every node enters one oracle at one address. Recomputing a call enters it there again.
    fn consume(&mut self, node: &Node, oracle: Oracle, address: &Address) {
        match self.consumers.entry(*node) {
            Entry::Vacant(entry) => {
                entry.insert((oracle, *address));
            }
            Entry::Occupied(entry) if *entry.get() != (oracle, *address) => {
                let (other, at) = *entry.get();
                self.violation(format!(
                    "node {node:02x?} enters {oracle:?} at {address:02x?} and {other:?} at {at:02x?}"
                ));
            }
            Entry::Occupied(_) => {}
        }
    }

    fn blake2b_input(&mut self, function: Function, oracle: Oracle, input: Vec<u8>) {
        match self.blake2b.entry((function, input)) {
            Entry::Vacant(entry) => {
                entry.insert(oracle);
            }
            Entry::Occupied(entry) if *entry.get() != oracle => {
                let ((function, input), other) = (entry.key().clone(), *entry.get());
                self.violation(format!(
                    "{oracle:?} and {other:?} hash the same input with {function:02x?}: \
                     {input:02x?}"
                ));
            }
            Entry::Occupied(_) => {}
        }
    }

    /// Checks everything recorded: the invariants of A2 and the separation of roles that ENC2
    /// and R5 need.
    ///
    /// - One payload per point: the violations found while recording include every F, H or T
    ///   address that carried two payloads.
    /// - One point per node: every node that F, H, T or the digit hash takes enters one oracle at
    ///   one address, and every secret address hashes one secret seed, which enters nothing
    ///   else. Two distinct calls of the specification that the signer gave one address, such as
    ///   two FORS secrets, hash the same input; one payload per point allows that, as it allows
    ///   any recomputation, but their equal outputs then enter two addresses.
    /// - One signed node per one-time key: every digit hash at one address hashes one node.
    /// - One counter per one-time key: each counter search tries counters from zero upward and
    ///   stops at the first that qualifies, every search at one address stops at the same
    ///   counter, and verification evaluates that counter there.
    /// - One length per role: every role has one input length, the one section 3 of
    ///   `docs/spec.md` gives it.
    /// - Separate inputs for separate roles: no two BLAKE2b calls of different roles hash the
    ///   same input with the same key, and the BLAKE2s-256 roles F, H and the digit hash have
    ///   pairwise different lengths, so none of their inputs are equal either.
    /// - No derived sibling is also hashed with H at the same address.
    pub(crate) fn check(&self) -> Report {
        let mut log = Log {
            violations: self.violations.clone(),
            violation_count: self.violation_count,
            ..Log::default()
        };

        for (&role, lengths) in &self.lengths {
            let specified = specified_length(role);
            if specified.is_none() || lengths.iter().ne(specified.iter()) {
                log.violation(format!(
                    "{role:?} has input lengths {lengths:?}, specified {specified:?}"
                ));
            }
        }
        let short: Vec<(&Role, &BTreeSet<usize>)> = self
            .lengths
            .iter()
            .filter(|((oracle, _), _)| matches!(oracle, Oracle::F | Oracle::H | Oracle::Digits))
            .collect();
        for (i, (role, lengths)) in short.iter().enumerate() {
            for (other, other_lengths) in &short[i + 1..] {
                if !lengths.is_disjoint(other_lengths) {
                    log.violation(format!(
                        "BLAKE2s-256 roles {role:?} and {other:?} share an input length"
                    ));
                }
            }
        }

        let mut nodes: HashMap<Address, Node> = HashMap::new();
        let mut accepted: HashMap<Address, (u32, usize)> = HashMap::new();
        // The search in progress: its address, node, next counter and whether it qualified.
        let mut search: Option<(Address, Node, u32, bool)> = None;
        let mut released = Vec::new();
        let mut finish = |log: &mut Log, search: Option<(Address, Node, u32, bool)>| {
            let Some((address, _, next, qualified)) = search else {
                return;
            };
            let counter = next - 1;
            if !qualified {
                log.violation(format!(
                    "the search at {address:02x?} stopped at counter {counter}, which does not \
                     qualify"
                ));
                return;
            }
            let (first, searches) = accepted.entry(address).or_insert((counter, 0));
            *searches += 1;
            if *first != counter {
                log.violation(format!(
                    "one-time key {address:02x?} accepted counters {first} and {counter}"
                ));
            }
        };
        for call in &self.digits {
            let node = *nodes.entry(call.address).or_insert(call.node);
            if node != call.node {
                log.violation(format!(
                    "one-time key {:02x?} signs {:02x?} and {:02x?}",
                    call.address, node, call.node
                ));
            }
            let Some(qualified) = call.qualified else {
                released.push(call);
                continue;
            };
            if call.counter == 0 {
                finish(&mut log, search.take());
                search = Some((call.address, call.node, 1, qualified));
                continue;
            }
            match &mut search {
                Some((address, node, next, done))
                    if *address == call.address
                        && *node == call.node
                        && *next == call.counter
                        && !*done =>
                {
                    *next += 1;
                    *done = qualified;
                }
                _ => log.violation(format!(
                    "counter {} at {:02x?} does not continue a search from zero that has not \
                     yet qualified",
                    call.counter, call.address
                )),
            }
        }
        finish(&mut log, search.take());
        for call in &released {
            match accepted.get(&call.address) {
                Some(&(counter, _)) if counter == call.counter => {}
                found => log.violation(format!(
                    "verification evaluates counter {} at {:02x?}, the search accepted {:?}",
                    call.counter,
                    call.address,
                    found.map(|&(counter, _)| counter)
                )),
            }
        }

        if let Some(seed) = self.secret_seed {
            if let Some((oracle, address)) = self.consumers.get(&seed) {
                log.violation(format!(
                    "the secret seed enters {oracle:?} at {address:02x?}"
                ));
            }
        }

        for address in &self.siblings {
            if self.payloads.contains_key(&(Oracle::H, *address)) {
                log.violation(format!(
                    "{address:02x?} is both a derived sibling and an H address"
                ));
            }
        }

        Report {
            violations: log.violations,
            violation_count: log.violation_count,
            calls: self.calls.clone(),
            one_time_keys: accepted.len(),
            shared_one_time_keys: accepted
                .values()
                .filter(|(_, searches)| *searches > 1)
                .count(),
            released_counters: released.len(),
        }
    }
}

/// Adds a call to the log of this thread, if it is recording.
fn with_log(add: impl FnOnce(&mut Log)) {
    RECORDING.with(|recording| {
        if let Some(log) = recording.borrow_mut().as_mut() {
            add(log);
        }
    });
}

fn fingerprint(bytes: &[u8]) -> u64 {
    let mut hasher = DefaultHasher::new();
    hasher.write(bytes);
    hasher.finish()
}

/// Records a call to F, H or T: the public seed padded to one block, the address, then `nodes`.
/// T also enters the BLAKE2b inputs.
pub(crate) fn tree_hash(oracle: Oracle, pk_seed: &Node, address: &Address, nodes: &[Node]) {
    with_log(|log| {
        let block = if oracle == Oracle::T { 128 } else { 64 };
        let primitive = match oracle {
            Oracle::T => Primitive::Blake2b,
            _ => Primitive::Blake2s,
        };
        let padding = [0; 128 - N];
        log.point(
            primitive,
            &[],
            &[
                pk_seed,
                &padding[..block - N],
                address,
                nodes.as_flattened(),
            ],
        );
        log.seed(pk_seed);
        let kind = (oracle == Oracle::T).then_some(address[9]);
        log.role((oracle, kind), block + address.len() + nodes.len() * N);
        log.address(oracle, address);
        let payload = fingerprint(nodes.as_flattened());
        match log.payloads.entry((oracle, *address)) {
            Entry::Vacant(entry) => {
                entry.insert(payload);
            }
            Entry::Occupied(entry) if *entry.get() != payload => {
                log.violation(format!("{oracle:?} at {address:02x?} with two payloads"));
            }
            Entry::Occupied(_) => {}
        }
        if oracle == Oracle::F && matches!(address[9], 5 | 6) {
            let seed = *log.secret_seed.get_or_insert(nodes[0]);
            if seed != nodes[0] {
                log.violation(format!("secret address {address:02x?} hashes another seed"));
            }
        } else {
            for node in nodes {
                log.consume(node, oracle, address);
            }
        }
        if oracle == Oracle::T {
            let input = [&pk_seed[..], &[0; 128 - N], address, nodes.as_flattened()].concat();
            log.blake2b_input(Function::Blake2b512, oracle, input);
        }
    });
}

/// Records a digit hash of the one-time key at `key` over `node` and `counter`. The signer's
/// counter search passes whether the counter qualified and the five words of the digest it
/// computed; the log checks that they are the digest of the input it records.
pub(crate) fn digit_hash(
    pk_seed: &Node,
    key: Position,
    node: &Node,
    counter: &[u8],
    search: Option<(bool, &[u32; 5])>,
) {
    #[cfg(feature = "sign")]
    if let Some((qualified, words)) = search {
        crate::ctgrind::digit_search(qualified, words);
    }
    with_log(|log| {
        log.seed(pk_seed);
        let address = key.address(Kind::WotsChain, [key.leaf, 0, 0]);
        let input = [WOTS_LABEL, pk_seed, &address, node, counter].concat();
        log.point(Primitive::Blake2s, &[], &[&input]);
        log.role((Oracle::Digits, None), input.len());
        log.address(Oracle::Digits, &address);
        if let Some((_, words)) = search {
            let digest = Blake2s256::digest(&input);
            if words
                .iter()
                .flat_map(|word| word.to_be_bytes())
                .ne(digest[..N].iter().copied())
            {
                log.violation(format!(
                    "the counter search at {address:02x?} hashed another input than the label, \
                     seed, address, node and counter"
                ));
            }
        }
        let Ok(counter) = <[u8; WOTS_COUNTER_BYTES]>::try_from(counter) else {
            log.violation(format!(
                "digit hash at {address:02x?} with a {}-byte counter",
                counter.len()
            ));
            return;
        };
        log.consume(node, Oracle::Digits, &address);
        log.digits.push(DigitCall {
            address,
            node: *node,
            counter: u32::from_be_bytes(counter),
            qualified: search.map(|(qualified, _)| qualified),
        });
    });
}

/// Records both BLAKE2b-512 calls of a message digest.
pub(crate) fn message_digest(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message: &[u8],
) {
    #[cfg(feature = "sign")]
    crate::ctgrind::message_digest(randomizer, public_key, message);
    with_log(|log| {
        log.seed(&public_key[..N]);
        let first = [MESSAGE_LABEL, randomizer, public_key, message].concat();
        let inner = inner_hash(randomizer, public_key, message);
        let second = [DIGEST_LABEL, randomizer, &public_key[..N], &inner, &[0; 4]].concat();
        log.point(Primitive::Blake2b, &[], &[&first]);
        log.point(Primitive::Blake2b, &[], &[&second]);
        log.role((Oracle::Message, None), first.len() - message.len());
        log.role((Oracle::Digest, None), second.len());
        log.blake2b_input(Function::Blake2b512, Oracle::Message, first);
        log.blake2b_input(Function::Blake2b512, Oracle::Digest, second);
    });
}

/// Records an unkeyed BLAKE2b-512 call of `input` that gave `output`.
pub(crate) fn blake2b(oracle: Oracle, input: &[u8], output: &[u8; 64]) {
    with_log(|log| {
        log.point(Primitive::Blake2b, &[], &[input]);
        if Blake2b512::digest(input)[..] != output[..] {
            log.violation(format!("{oracle:?} output is not BLAKE2b-512 of its input"));
        }
        log.role((oracle, None), input.len());
        log.blake2b_input(Function::Blake2b512, oracle, input.to_vec());
    });
}

/// Records a keyed BLAKE2b-512 call of `message` under `key` that gave `tag`. `message_bytes` of
/// the message are the caller's message.
pub(crate) fn keyed(
    oracle: Oracle,
    key: &[u8],
    message: &[u8],
    tag: &[u8; 64],
    message_bytes: usize,
) {
    #[cfg(feature = "sign")]
    if oracle == Oracle::Seeds {
        crate::ctgrind::seed_tag(tag);
    }
    with_log(|log| {
        match key.len() {
            40 => log.point(Primitive::Blake2bKey40, key, &[message]),
            20 => log.point(Primitive::Blake2bKey20, key, &[message]),
            length => log.violation(format!("{oracle:?} with a {length}-byte key")),
        }
        let mut mac = Blake2bMac512::new_from_slice(key).expect("a BLAKE2b key fits one block");
        mac.update(message);
        if mac.finalize().into_bytes()[..] != tag[..] {
            log.violation(format!(
                "{oracle:?} tag is not keyed BLAKE2b-512 of its input"
            ));
        }
        // Both uses of SK.prf start with the public seed. A derived sibling ends with its
        // address, whose index is 1.
        let address_at = message.len().saturating_sub(22).max(N);
        if matches!(oracle, Oracle::Randomizer | Oracle::Sibling) && message.len() >= N {
            log.seed(&message[..N]);
        }
        if let (Oracle::Sibling, Ok(address)) = (oracle, Address::try_from(&message[address_at..]))
        {
            log.address(oracle, &address);
            if address[22 - 4..] != 1u32.to_be_bytes() {
                log.violation(format!(
                    "derived sibling at index other than 1: {address:02x?}"
                ));
            }
            log.siblings.insert(address);
        }
        log.role((oracle, None), message.len().saturating_sub(message_bytes));
        log.blake2b_input(
            Function::KeyedBlake2b512(key.to_vec()),
            oracle,
            message.to_vec(),
        );
    });
}
