//! Reference key generation and signing.
//!
//! Signing is deterministic: the same key and message always give the same signature. The
//! signer retains its prepared top tree and rebuilds the selected lower trees. It wipes its seeds on
//! drop but is not hardened against side channels or fault injection.
use crate::hash::{message_digest, truncate, Address, Hashes, Kind, MessageDigest, Node, Position};
use crate::params::{
    FORS_HEIGHT, FORS_PROOF_BYTES, FORS_TREES, HEIGHTS, KEY_LABEL, LIVE_HEIGHTS, MESSAGE_LABEL, N,
    PRUNED_NODE_LABEL, PRUNED_POSITION_BITS, PUBLIC_KEY_BYTES, PUBLISHED_PARAMETER_BLOCK,
    SIGNATURE_BYTES, WOTS_BYTES, WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_MAX_DIGIT,
};
use crate::primitive::{blake2b_512, keyed_blake2b_512, keyed_blake2b_512_into, wipe, KeyedPrefix};
#[cfg(feature = "trace")]
use crate::trace::Stopwatch;
use crate::trace::{KeygenTrace, Laps, SignTrace, TreeTrace, Untimed};
use crate::{fors, wots};
use alloc::{boxed::Box, vec, vec::Vec};
use zeroize::{Zeroize, Zeroizing};

/// Every level of a Merkle tree, leaves first, root last.
type Levels = Vec<Vec<Node>>;

const TOP_LAYER: usize = HEIGHTS.len() - 1;

/// Bytes of the eighteen FORS proofs of a signature.
const FORS_BYTES: usize = FORS_TREES * FORS_PROOF_BYTES;

/// Selects the top tree built during key generation. Both modes share a verifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum KeyMode {
    Regular = 0,
    Custody = 1,
}

/// Writes SK.seed (role 0) to `seed` and SK.prf (role 1) to `prf`, derived from the entire 40-byte
/// secret `key`. Mode, role and the parameter hash separate them. `tag` holds the tag of each
/// derivation in turn. The keyed BLAKE2b states are wiped when they drop; the caller wipes `tag`,
/// `seed` and `prf`.
pub(crate) fn derive_secrets(
    key: &[u8; 2 * N],
    mode: KeyMode,
    tag: &mut [u8; 64],
    seed: &mut Node,
    prf: &mut Node,
) {
    let parameters = blake2b_512(&[PUBLISHED_PARAMETER_BLOCK]);
    #[cfg(test)]
    crate::log::blake2b(
        crate::log::Oracle::Parameters,
        PUBLISHED_PARAMETER_BLOCK,
        &parameters,
    );
    derive_secret(key, mode, 0, &parameters, tag, seed);
    derive_secret(key, mode, 1, &parameters, tag, prf);
}

/// Writes the secret of `role` to `secret`: the first 20 bytes of the tag of `key` over the key
/// label, the mode, the role and the parameter hash, which it writes to `tag`.
fn derive_secret(
    key: &[u8; 2 * N],
    mode: KeyMode,
    role: u8,
    parameters: &[u8; 64],
    tag: &mut [u8; 64],
    secret: &mut Node,
) {
    keyed_blake2b_512_into(key, KEY_LABEL, &[&[mode as u8, role], parameters], tag);
    #[cfg(test)]
    crate::log::keyed(
        crate::log::Oracle::Seeds,
        key,
        &[KEY_LABEL, &[mode as u8, role], parameters].concat(),
        tag,
        0,
    );
    secret.copy_from_slice(&tag[..N]);
}

/// A signing key: two secret seeds, the public seed and the prepared top tree.
pub struct SigningKey {
    mode: KeyMode,
    sk_seed: Box<Node>,
    sk_prf: Box<Node>,
    public_key: [u8; PUBLIC_KEY_BYTES],
    hashes: Hashes,
    top: Levels,
}

/// Borrow the original argument so unwinding wipes it in place, even if the
/// first clock read panics before key generation starts.
struct SecretInput<'a>(&'a mut [u8; 2 * N]);

impl Drop for SecretInput<'_> {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl SigningKey {
    /// Derives both `SK.seed` and `SK.prf` from the full 40-byte `secret` and the selected mode.
    /// Generate the secret uniformly at random or derive it with a keyed pseudorandom function.
    /// Retain the mode for recovery. Choose a fresh uniform public seed `pk_seed` for each
    /// key, or derive it with a keyed pseudorandom function on a path unique to that key.
    /// Use separate paths across modes and scheme revisions. Key derivation uses
    /// `pk_seed` unchanged, even when the signing secrets change.
    ///
    /// Regular setup builds 512 leaves. Custody setup distributes the full top
    /// tree across available CPUs when built with the default standard-library support.
    ///
    /// The signer wipes its copy of `secret` even if key generation unwinds. The caller
    /// remains responsible for wiping its own copy. The key wipes both seeds on drop.
    #[must_use]
    pub fn from_seed(mode: KeyMode, mut secret: [u8; 2 * N], pk_seed: Node) -> Self {
        Self::build(mode, &mut secret, pk_seed, default_workers, || Untimed).0
    }

    /// [`Self::from_seed`], also timing each phase of the key setup with `clock`, which
    /// returns nanoseconds. Gives the same key.
    #[cfg(feature = "trace")]
    #[must_use]
    pub fn from_seed_traced(
        mode: KeyMode,
        mut secret: [u8; 2 * N],
        pk_seed: Node,
        clock: &mut dyn FnMut() -> u64,
    ) -> (Self, KeygenTrace) {
        Self::build(mode, &mut secret, pk_seed, default_workers, || {
            Stopwatch::new(clock)
        })
    }

    /// Runs [`key_gen`] on `secret` and on zeroed slots for the derived secrets. `secret` and the
    /// slots are wiped when key generation ends or unwinds.
    pub(crate) fn build<L: Laps>(
        mode: KeyMode,
        secret: &mut [u8; 2 * N],
        pk_seed: Node,
        workers: impl FnOnce() -> usize,
        start: impl FnOnce() -> L,
    ) -> (Self, KeygenTrace) {
        let input = SecretInput(secret);
        let workers = workers();
        let stopwatch = &mut start();
        let mut tag = Zeroizing::new([0; 64]);
        let mut seed = Zeroizing::new([0; N]);
        let mut prf = Zeroizing::new([0; N]);
        key_gen(
            mode, input.0, &pk_seed, workers, stopwatch, &mut tag, &mut seed, &mut prf,
        )
    }

    /// The public seed followed by the hypertree root.
    #[must_use]
    pub fn public_key(&self) -> [u8; PUBLIC_KEY_BYTES] {
        self.public_key
    }

    /// Signs the exact `message` bytes. The caller enforces the lifetime budget across all
    /// copies and restores of this key: 2^21 signatures in regular mode or 2^28 in custody mode.
    #[must_use]
    pub fn sign(&self, message: &[u8]) -> [u8; SIGNATURE_BYTES] {
        let mut trace = SignTrace::default();
        self.sign_buffered(|out, secret| sign_honest(self, message, &mut trace, out, secret))
    }

    /// [`Self::sign`], also timing each phase of the signature with `clock`, which returns
    /// nanoseconds. Gives the same signature.
    #[cfg(feature = "trace")]
    #[must_use]
    pub fn sign_traced(
        &self,
        message: &[u8],
        clock: &mut dyn FnMut() -> u64,
    ) -> ([u8; SIGNATURE_BYTES], SignTrace) {
        let mut trace = SignTrace::default();
        let signature =
            self.sign_choosing(message, &Honest, &mut Stopwatch::new(clock), &mut trace);
        (signature, trace)
    }

    /// Every level of the prepared top tree, leaves first.
    #[cfg(test)]
    pub(crate) fn top_levels(&self) -> &[Vec<Node>] {
        &self.top
    }

    /// Signs with another rule for accepting a one-time counter, so tests can build signatures
    /// that break or bend that rule in one layer: each layer takes the first counter from zero
    /// upward that `sum_ok` accepts. Only test builds have it: an honest signer always takes the
    /// smallest qualifying counter.
    #[cfg(test)]
    pub(crate) fn sign_with(
        &self,
        message: &[u8],
        sum_ok: impl Fn(usize, bool, u32) -> bool,
    ) -> [u8; SIGNATURE_BYTES] {
        let mut trace = SignTrace::default();
        self.sign_choosing(message, &Bent(sum_ok), &mut Untimed, &mut trace)
    }

    /// Signs `digest` with `randomizer` in its first field, skipping the randomizer search, so
    /// tests can sign at any hypertree position and FORS leaves. Only test builds have it. The
    /// signature verifies only if `digest` is the message digest of `randomizer`.
    #[cfg(test)]
    pub(crate) fn sign_digest(
        &self,
        randomizer: Node,
        digest: MessageDigest,
    ) -> [u8; SIGNATURE_BYTES] {
        let mut trace = SignTrace::default();
        self.sign_buffered(|out, secret| {
            sign_found(
                self,
                &randomizer,
                &digest,
                &Honest,
                &mut Untimed,
                &mut trace,
                out,
                secret,
            );
        })
    }

    /// Signs, giving each layer the counter and digits of `rule`, and times each phase with
    /// `stopwatch` into `trace`.
    #[cfg(any(feature = "trace", test))]
    fn sign_choosing(
        &self,
        message: &[u8],
        rule: &impl CounterRule,
        stopwatch: &mut impl Laps,
        trace: &mut SignTrace,
    ) -> [u8; SIGNATURE_BYTES] {
        self.sign_buffered(|out, secret| {
            sign_message(self, message, rule, stopwatch, trace, out, secret);
        })
    }

    /// Runs `write` on a zeroed signature buffer and a slot for secrets, both wiped when
    /// signing ends or unwinds, and returns the signature. The buffer is on the heap and never
    /// grows: returning only the signature keeps one copy of it on the stack, which small
    /// devices need.
    fn sign_buffered(
        &self,
        write: impl FnOnce(&mut [u8; SIGNATURE_BYTES], &mut Node),
    ) -> [u8; SIGNATURE_BYTES] {
        let mut candidate = Zeroizing::new(vec![0; SIGNATURE_BYTES]);
        // Each FORS leaf secret in turn.
        let mut secret = Zeroizing::new([0; N]);
        write(candidate.as_mut_slice().try_into().unwrap(), &mut secret);
        candidate.as_slice().try_into().unwrap()
    }

    /// Tries counters from zero until the position belongs to the prepared top tree. The BLAKE2b
    /// takes the message, so the randomizer depends on it through the secret key. The counter
    /// comes last, so the BLAKE2b state after the message is computed once and each trial appends
    /// four bytes.
    /// Returns the randomizer, its message digest and how many randomizers it tried.
    fn randomizer(&self, message: &[u8]) -> (Node, MessageDigest, u32) {
        let mac = self.randomizer_prefix(message);
        let mut counter = 0u32;
        loop {
            let tag = mac.finish(&counter.to_be_bytes());
            #[cfg(test)]
            crate::log::keyed(
                crate::log::Oracle::Randomizer,
                &self.sk_prf[..],
                &[
                    &self.hashes.pk_seed,
                    MESSAGE_LABEL,
                    message,
                    &counter.to_be_bytes(),
                ]
                .concat(),
                &tag,
                message.len(),
            );
            let randomizer = truncate(&tag);
            let digest = message_digest(&randomizer, &self.public_key, message);
            if digest.grind == 0
                && (matches!(self.mode, KeyMode::Custody)
                    || digest.index & PRUNED_POSITION_BITS == 0)
            {
                return (randomizer, digest, counter.saturating_add(1));
            }
            if counter == u32::MAX {
                unreachable!("randomizer counter exhausted")
            }
            counter += 1;
        }
    }

    /// The keyed BLAKE2b state of the randomizer search before the counter: SK.prf as the key,
    /// then the public seed, the message label and the message.
    fn randomizer_prefix(&self, message: &[u8]) -> KeyedPrefix {
        KeyedPrefix::new(
            &self.sk_prf,
            &self.hashes.pk_seed,
            &[MESSAGE_LABEL, message],
        )
    }

    /// Writes the secret of FORS leaf `index`, counted across all trees, to `secret`. The
    /// caller wipes it after its last use.
    fn fors_secret(&self, key: Position, index: u32, secret: &mut Node) {
        let address = key.address(Kind::ForsSecret, [key.leaf, 0, index]);
        *secret = self.hashes.f(address, &self.sk_seed);
    }

    /// Builds the FORS tree whose first leaf is `first` one leaf at a time, holding one waiting
    /// left node per height instead of every level, and returns its root and the sibling path
    /// of leaf `chosen`, lowest sibling first. It hashes the same nodes at the same addresses as
    /// building every level, only in a different order, so the output is the same. `secret`
    /// holds each leaf secret in turn.
    fn fors_tree(
        &self,
        key: Position,
        first: u32,
        chosen: u32,
        secret: &mut Node,
    ) -> (Node, [Node; FORS_HEIGHT]) {
        let mut path = [[0; N]; FORS_HEIGHT];
        let mut waiting = [[0; N]; FORS_HEIGHT];
        let mut tree_root = [0; N];
        for leaf in 0..1u32 << FORS_HEIGHT {
            self.fors_secret(key, first + leaf, secret);
            let mut node = self.hashes.f(key.fors_node(0, first + leaf), secret);
            let (mut height, mut index) = (0, leaf);
            loop {
                if height == FORS_HEIGHT {
                    tree_root = node;
                    break;
                }
                if index == (chosen >> height) ^ 1 {
                    path[height] = node;
                }
                if index & 1 == 0 {
                    waiting[height] = node;
                    break;
                }
                index >>= 1;
                height += 1;
                node = self.hashes.h(
                    key.fors_node(height as u32, (first >> height) + index),
                    &waiting[height - 1],
                    &node,
                );
            }
        }
        (tree_root, path)
    }

    /// Writes chain `chain` of the one-time key at `key`, from its secret start to step `to`,
    /// to `value`, by the steps of [`wots::chain`]. Every value below the step a signature
    /// reveals is secret, so the chain runs in one place: each step overwrites the value before
    /// it, and the caller owns what remains.
    fn secret_chain(&self, key: Position, chain: usize, to: u32, value: &mut Node) {
        let address = key.address(Kind::WotsSecret, [key.leaf, chain as u32, 0]);
        *value = self.hashes.f(address, &self.sk_seed);
        for step in 0..to {
            let address = key.address(Kind::WotsChain, [key.leaf, chain as u32, step]);
            *value = self.hashes.f(address, value);
        }
    }

    fn wots_public_key(&self, key: Position) -> Node {
        let mut endpoints = [[0; N]; WOTS_CHAINS];
        let mut chain = 0;
        while chain < WOTS_CHAINS {
            self.secret_chain(key, chain, WOTS_MAX_DIGIT, &mut endpoints[chain]);
            chain += 1;
        }
        wots::compress_endpoints(&self.hashes, key, &endpoints)
    }

    /// The right sibling at height `height` of the tree at `key`, derived from SK.prf in place
    /// of the subtree that a regular key omits.
    fn derived_sibling(&self, key: Position, height: u32) -> Node {
        let address = key.tree_node(height, 1);
        let tag = keyed_blake2b_512(
            &self.sk_prf,
            &self.hashes.pk_seed,
            &[PRUNED_NODE_LABEL, &address],
        );
        #[cfg(test)]
        crate::log::keyed(
            crate::log::Oracle::Sibling,
            &self.sk_prf[..],
            &[&self.hashes.pk_seed, PRUNED_NODE_LABEL, &address].concat(),
            &tag,
            0,
        );
        truncate(&tag)
    }

    /// The one-time public keys of the first `2^height` leaves of the tree at `key`.
    ///
    /// With more than one worker, thread `i` fills chunk `i` of `chunks_mut(chunk_size)` from leaf
    /// `i * chunk_size`, and the scope returns once every thread has. The chunks then hold the
    /// leaves that `fill_leaves(key, 0, &mut leaves)` writes: `LeafChunksRefine` of
    /// `fv/Refinement` states it for every chunk size.
    fn leaves(&self, key: Position, height: usize, workers: usize) -> Vec<Node> {
        let mut leaves = vec![[0; N]; 1 << height];
        #[cfg(feature = "std")]
        if workers > 1 {
            let chunk_size = leaves.len().div_ceil(workers);
            std::thread::scope(|scope| {
                for (i, chunk) in leaves.chunks_mut(chunk_size).enumerate() {
                    scope.spawn(move || self.fill_leaves(key, i * chunk_size, chunk));
                }
            });
            return leaves;
        }
        #[cfg(not(feature = "std"))]
        let _ = workers;
        self.fill_leaves(key, 0, &mut leaves);
        leaves
    }

    /// Writes the one-time public keys of leaves `start`, `start + 1`, … of the tree at `key`
    /// to `chunk`.
    fn fill_leaves(&self, key: Position, start: usize, chunk: &mut [Node]) {
        let mut offset = 0;
        while offset < chunk.len() {
            chunk[offset] = self.wots_public_key(Position {
                leaf: (start + offset) as u32,
                ..key
            });
            offset += 1;
        }
    }
}

/// Writes the eighteen FORS proofs to `out` and returns the FORS public key. `secret` holds
/// each leaf secret in turn, and the caller wipes it.
fn fors_sign(
    signer: &SigningKey,
    digest: &MessageDigest,
    out: &mut [u8; FORS_BYTES],
    secret: &mut Node,
) -> Node {
    let key = Position::new(0, digest.index);
    let mut roots = [[0; N]; FORS_TREES];
    for tree in 0..FORS_TREES {
        let first = fors::first_leaf(tree);
        let chosen = digest.fors_leaves[tree];
        let (tree_root, path) = signer.fors_tree(key, first, chosen, secret);
        let proof = tree * FORS_PROOF_BYTES;
        signer.fors_secret(key, first + chosen, secret);
        out[proof..proof + N].copy_from_slice(secret);
        let mut height = 0;
        while height < FORS_HEIGHT {
            let sibling = proof + (1 + height) * N;
            out[sibling..sibling + N].copy_from_slice(&path[height]);
            height += 1;
        }
        roots[tree] = tree_root;
    }
    fors::compress_roots(&signer.hashes, key, &roots)
}

/// Writes the one-time signature with `counter` and its `digits` under the key at `key` to
/// `out`: the counter, then each chain advanced from its secret start by its digit. The
/// chains run in place in the signature buffer, which is wiped unless signing completes.
fn wots_sign(
    signer: &SigningKey,
    key: Position,
    counter: u32,
    digits: &wots::Digits,
    out: &mut [u8; WOTS_BYTES],
) {
    out[..WOTS_COUNTER_BYTES].copy_from_slice(&counter.to_be_bytes());
    let mut chain = 0;
    while chain < WOTS_CHAINS {
        let start = WOTS_COUNTER_BYTES + chain * N;
        let value = (&mut out[start..start + N]).try_into().unwrap();
        signer.secret_chain(key, chain, digits[chain], value);
        chain += 1;
    }
}

/// Build the live part of this tree, then fold in each omitted right sibling, timing each
/// of the three with `stopwatch`.
fn tree(
    signer: &SigningKey,
    key: Position,
    workers: usize,
    stopwatch: &mut impl Laps,
) -> (Levels, TreeTrace) {
    let full = HEIGHTS[key.layer];
    let live = match signer.mode {
        KeyMode::Regular => LIVE_HEIGHTS[key.layer],
        KeyMode::Custody => full,
    };
    let leaves = signer.leaves(key, live, workers);
    let leaves_ns = stopwatch.lap();
    let mut levels = merkle_levels(&signer.hashes, leaves, |h, i| key.tree_node(h, i));
    let merkle_ns = stopwatch.lap();
    for h in live..full {
        let sibling = signer.derived_sibling(key, h as u32);
        let top = levels.len() - 1;
        levels[top].push(sibling);
        let parent = signer.hashes.h(
            key.tree_node(h as u32 + 1, 0),
            &levels[top][0],
            &levels[top][1],
        );
        levels.push(Vec::from([parent]));
    }
    let trace = TreeTrace {
        leaves_ns,
        merkle_ns,
        pruned_ns: stopwatch.lap(),
    };
    (levels, trace)
}

/// The signing key of the 40-byte `secret`, the mode and the public seed. Derives SK.seed and
/// SK.prf into `seed` and `prf` through `tag`, wipes `secret` and `tag`, makes the key with
/// [`with_seeds`], wipes `seed` and `prf`, and builds the top tree with [`prepare_top`].
#[allow(clippy::too_many_arguments)]
fn key_gen(
    mode: KeyMode,
    secret: &mut [u8; 2 * N],
    pk_seed: &Node,
    workers: usize,
    stopwatch: &mut impl Laps,
    tag: &mut [u8; 64],
    seed: &mut Node,
    prf: &mut Node,
) -> (SigningKey, KeygenTrace) {
    derive_secrets(secret, mode, tag, seed, prf);
    wipe(secret);
    wipe(tag);
    let secrets_ns = stopwatch.lap();
    let mut key = with_seeds(mode, seed, prf, pk_seed);
    wipe(seed);
    wipe(prf);
    let top = prepare_top(&mut key, workers, stopwatch);
    (key, KeygenTrace { secrets_ns, top })
}

/// A key that holds the seeds `seed` and `prf` and the public seed, before its top tree is
/// built: the public key is the public seed followed by zero bytes.
fn with_seeds(mode: KeyMode, seed: &Node, prf: &Node, pk_seed: &Node) -> SigningKey {
    let mut public_key = [0; PUBLIC_KEY_BYTES];
    public_key[..N].copy_from_slice(pk_seed);
    SigningKey {
        mode,
        hashes: Hashes::new(pk_seed),
        sk_seed: boxed(seed),
        sk_prf: boxed(prf),
        public_key,
        top: Vec::new(),
    }
}

/// Builds the top tree of `key`, keeps its levels and writes its root to the public key. A
/// custody key fills the leaves with `workers` threads, and a regular key with one.
fn prepare_top(key: &mut SigningKey, workers: usize, stopwatch: &mut impl Laps) -> TreeTrace {
    let workers = if matches!(key.mode, KeyMode::Custody) {
        workers
    } else {
        1
    };
    let (levels, timings) = tree(key, Position::new(TOP_LAYER, 0), workers, stopwatch);
    key.top = levels;
    key.public_key[N..].copy_from_slice(root(&key.top));
    timings
}

/// Writes the signature of `message` by an honest signer with no clock to `out`.
/// [`SigningKey::sign`] returns these bytes.
fn sign_honest(
    signer: &SigningKey,
    message: &[u8],
    timings: &mut SignTrace,
    out: &mut [u8; SIGNATURE_BYTES],
    secret: &mut Node,
) {
    sign_message(signer, message, &Honest, &mut Untimed, timings, out, secret);
}

/// Writes the signature of `message` to `out`: the randomizer search, then [`sign_found`].
fn sign_message(
    signer: &SigningKey,
    message: &[u8],
    rule: &impl CounterRule,
    stopwatch: &mut impl Laps,
    timings: &mut SignTrace,
    out: &mut [u8; SIGNATURE_BYTES],
    secret: &mut Node,
) {
    let (randomizer, digest, tries) = signer.randomizer(message);
    timings.randomizer_ns = stopwatch.lap();
    timings.randomizer_tries = tries;
    sign_found(
        signer,
        &randomizer,
        &digest,
        rule,
        stopwatch,
        timings,
        out,
        secret,
    );
}

/// Writes the signature with `randomizer` and its `digest` to `out`, field by field: the
/// randomizer, the FORS proofs, then for each layer the one-time signature of the node below
/// and the authentication path of its one-time key. `secret` holds each FORS leaf secret in
/// turn.
#[allow(clippy::too_many_arguments)]
fn sign_found(
    signer: &SigningKey,
    randomizer: &Node,
    digest: &MessageDigest,
    rule: &impl CounterRule,
    stopwatch: &mut impl Laps,
    timings: &mut SignTrace,
    out: &mut [u8; SIGNATURE_BYTES],
    secret: &mut Node,
) {
    out[..N].copy_from_slice(randomizer);
    let fors = (&mut out[N..N + FORS_BYTES]).try_into().unwrap();
    let mut signed = fors_sign(signer, digest, fors, secret);
    timings.fors_ns = stopwatch.lap();
    let mut index = digest.index;
    let mut offset = N + FORS_BYTES;
    for layer in 0..HEIGHTS.len() {
        let key = Position::new(layer, index);
        let (counter, digits) = rule.counter(&signer.hashes.pk_seed, layer, key, &signed);
        timings.wots_search_ns[layer] = stopwatch.lap();
        timings.wots_tries[layer] = counter.saturating_add(1);
        let wots = (&mut out[offset..offset + WOTS_BYTES]).try_into().unwrap();
        wots_sign(signer, key, counter, &digits, wots);
        offset += WOTS_BYTES;
        timings.wots_chains_ns[layer] = stopwatch.lap();
        let path = &mut out[offset..offset + HEIGHTS[layer] * N];
        if layer == TOP_LAYER {
            signed = write_path(&signer.top, key.leaf, path);
        } else {
            let (levels, tree_timings) = tree(signer, key, 1, stopwatch);
            timings.lower_trees[layer] = tree_timings;
            signed = write_path(&levels, key.leaf, path);
        }
        offset += HEIGHTS[layer] * N;
        index = key.tree;
        timings.paths_ns += stopwatch.lap();
    }
    assert!(offset == SIGNATURE_BYTES, "incomplete signature");
}

/// Writes the sibling of `leaf` and of each of its ancestors below the root to `out`, lowest
/// first, and returns the root.
fn write_path(levels: &Levels, leaf: u32, out: &mut [u8]) -> Node {
    let mut height = 0;
    while height + 1 < levels.len() {
        let sibling = &levels[height][((leaf >> height) ^ 1) as usize];
        out[height * N..(height + 1) * N].copy_from_slice(sibling);
        height += 1;
    }
    *root(levels)
}

/// How a signer finds the counter of a one-time signature: the counter for the one-time key at
/// `key` of layer `layer` and the node it signs, with the digits of its digit hash.
trait CounterRule {
    fn counter(
        &self,
        pk_seed: &Node,
        layer: usize,
        key: Position,
        node: &Node,
    ) -> (u32, wots::Digits);
}

/// The rule of an honest signer in every layer: the smallest counter whose digit hash
/// qualifies.
struct Honest;

impl CounterRule for Honest {
    fn counter(
        &self,
        pk_seed: &Node,
        _layer: usize,
        key: Position,
        node: &Node,
    ) -> (u32, wots::Digits) {
        wots::smallest_counter(pk_seed, key, node)
    }
}

/// A rule of test builds: the first counter from zero upward whose leading bit and digit sum
/// the function accepts for the layer.
#[cfg(test)]
struct Bent<F>(F);

#[cfg(test)]
impl<F: Fn(usize, bool, u32) -> bool> CounterRule for Bent<F> {
    fn counter(
        &self,
        pk_seed: &Node,
        layer: usize,
        key: Position,
        node: &Node,
    ) -> (u32, wots::Digits) {
        let accept = |clear, sum| self.0(layer, clear, sum);
        let (counter, words) = wots::first_counter(pk_seed, key, node, accept);
        (counter, wots::digits_from_words(&words))
    }
}

/// The threads a custody build uses: every available CPU.
#[cfg(feature = "std")]
fn default_workers() -> usize {
    std::thread::available_parallelism().map_or(1, usize::from)
}

/// The threads a custody build uses: one, without the standard library.
#[cfg(not(feature = "std"))]
fn default_workers() -> usize {
    1
}

/// A heap copy of a secret seed, written in place so that no stack temporary holds it.
fn boxed(secret: &Node) -> Box<Node> {
    let mut boxed = Box::new([0; N]);
    boxed.copy_from_slice(secret);
    boxed
}

impl Drop for SigningKey {
    fn drop(&mut self) {
        self.sk_seed.zeroize();
        self.sk_prf.zeroize();
    }
}

/// Every level of the Merkle tree over `leaves`, whose number is a power of two.
/// `address_at(height, index)` addresses the parent at that height.
fn merkle_levels(
    hashes: &Hashes,
    leaves: Vec<Node>,
    address_at: impl Fn(u32, u32) -> Address,
) -> Levels {
    let mut levels = Vec::from([leaves]);
    let mut height = 1;
    loop {
        let below = &levels[levels.len() - 1];
        if below.len() == 1 {
            break;
        }
        let mut parents = Vec::with_capacity(below.len() / 2);
        for index in 0..below.len() / 2 {
            parents.push(hashes.h(
                address_at(height, index as u32),
                &below[2 * index],
                &below[2 * index + 1],
            ));
        }
        levels.push(parents);
        height += 1;
    }
    levels
}

/// The sibling of `leaf` and of each of its ancestors below the root, lowest first.
#[cfg(test)]
fn sibling_path(levels: &Levels, leaf: u32) -> impl Iterator<Item = &Node> {
    levels[..levels.len() - 1]
        .iter()
        .enumerate()
        .map(move |(height, nodes)| &nodes[((leaf >> height) ^ 1) as usize])
}

fn root(levels: &Levels) -> &Node {
    &levels[levels.len() - 1][0]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn key_generation_wipes_the_secret_if_the_first_clock_read_panics() {
        let mut secret = [0x55; 2 * N];
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            SigningKey::build(
                KeyMode::Regular,
                &mut secret,
                [0; N],
                default_workers,
                || -> Untimed { panic!("clock failed") },
            )
        }));
        assert!(result.is_err());
        assert_eq!(secret, [0; 2 * N]);
    }

    /// Streaming a FORS tree gives the root and sibling path that building every level gives,
    /// for every leaf a signature can choose.
    #[test]
    fn streamed_fors_tree_matches_every_level_built() {
        let key = SigningKey::from_seed(KeyMode::Regular, [1; 2 * N], [3; N]);
        for (tree, index) in [(0, 0x1234_5678), (FORS_TREES - 1, 0xffff_ff00)] {
            let position = Position::new(0, index);
            let first = fors::first_leaf(tree);
            let mut secret = [0; N];
            let leaves = (0..1 << FORS_HEIGHT)
                .map(|leaf| {
                    key.fors_secret(position, first + leaf, &mut secret);
                    key.hashes.f(position.fors_node(0, first + leaf), &secret)
                })
                .collect();
            let levels = merkle_levels(&key.hashes, leaves, |height, index| {
                position.fors_node(height, (first >> height) + index)
            });
            for chosen in 0..1 << FORS_HEIGHT {
                let (tree_root, path) = key.fors_tree(position, first, chosen, &mut secret);
                assert_eq!(tree_root, *root(&levels), "leaf {chosen}");
                assert!(
                    path.iter().eq(sibling_path(&levels, chosen)),
                    "leaf {chosen}"
                );
            }
        }
    }
}
