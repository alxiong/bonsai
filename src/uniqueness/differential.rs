//! Check A4 of `fv/plans/address-uniqueness.md`: the Rust signer makes the hash calls that the
//! Lean specification makes.
//!
//! Each test runs the dump executable of `fv/TraceDump.lean` for a key and a list of signatures,
//! makes the same key and signatures in Rust while the address log of `src/log.rs` transcribes
//! every call, and compares the two lists of calls as they arrive. A call is the primitive, its
//! key and its exact input bytes, so equal calls are equal points of the random oracle. Each
//! signature must also be byte for byte the dump's, and verify.
//!
//! The comparison is exact up to two differences, which it accounts for:
//!
//! - **Order of the hypertree parents.** Rust builds each tree of the hypertree level by level:
//!   all its leaves, then the parents of each height. The specification builds it recursively:
//!   the left subtree, the right subtree, then the parent (`subtree` in
//!   `fv/Surface/Spec/Merkle.lean`). The parents (H at address type 2) therefore come in another
//!   order, and the comparison counts them as a multiset per operation. Every other call,
//!   including the leaves, the derived siblings and every FORS call, is compared in order.
//! - **The top tree in every signature.** Rust keeps the top tree from key generation. The
//!   specification's `xmssSign` rebuilds the tree of every layer, the top tree included. So
//!   each signature of the specification ends with the calls that key generation makes after
//!   deriving the seeds, in the same order, and its parents include the top tree's again.
//!
//! The tests are ignored by default, since they need the dump: run `lake build tracedump` in
//! `fv/`, then set `BONSAI_TRACEDUMP` to `fv/.lake/build/bin/tracedump`.
use super::log_checks::{digest, edge_leaves, edge_positions, random, random_message, verifies_at};
use crate::hash::Node;
use crate::log::{Log, Point};
use crate::params::{FORS_TREES, N};
use crate::trace::Stopwatch;
use crate::{verify, KeyMode, SigningKey};
use core::cell::RefCell;
use std::{
    boxed::Box,
    collections::HashMap,
    format,
    hash::{DefaultHasher, Hasher},
    io::{BufRead, BufReader, Lines},
    println,
    process::{Child, ChildStdout, Command, Stdio},
    rc::Rc,
    string::{String, ToString},
    time::Instant,
    vec,
    vec::Vec,
};

/// The environment variable that names the dump executable.
const DUMP: &str = "BONSAI_TRACEDUMP";

/// The calls of key generation before the top tree: the parameter hash, SK.seed and SK.prf.
const SEED_CALLS: usize = 3;

fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(2 * bytes.len());
    for byte in bytes {
        out.push(char::from(DIGITS[usize::from(byte >> 4)]));
        out.push(char::from(DIGITS[usize::from(byte & 15)]));
    }
    out
}

/// A call as the dump prints it: the primitive, the key if any, and the input, in hexadecimal.
fn line(point: Point<'_>) -> String {
    let name = point.primitive.name();
    if point.key.is_empty() {
        format!("{name} {}", hex(point.input))
    } else {
        format!("{name} {} {}", hex(point.key), hex(point.input))
    }
}

/// Whether a line of the dump is a call, rather than a header or a result.
fn is_call(line: &str) -> bool {
    line.starts_with("blake2")
}

/// Whether a call is a hypertree parent: BLAKE2s of 126 bytes (H) at address type 2. The
/// address starts at byte 64 of the input and its type is its byte 9.
fn is_parent(line: &str) -> bool {
    const START: usize = "blake2s ".len();
    line.len() == START + 2 * 126
        && line.starts_with("blake2s ")
        && &line[START + 2 * 73..START + 2 * 74] == "02"
}

fn fingerprint(line: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    hasher.write(line.as_bytes());
    hasher.finish()
}

/// A signature of a test: of a message, or at a chosen digest with a chosen randomizer.
enum Signing {
    Message(Vec<u8>),
    At {
        randomizer: Node,
        index: u32,
        leaves: [u32; FORS_TREES],
    },
}

impl Signing {
    /// The operation on the dump's command line, which the dump repeats in its header line.
    fn op(&self) -> String {
        match self {
            Signing::Message(message) => format!("sign:{}", hex(message)),
            Signing::At {
                randomizer,
                index,
                leaves,
            } => format!(
                "at:{}:{index}:{}",
                hex(randomizer),
                leaves.map(|leaf| leaf.to_string()).join(",")
            ),
        }
    }

    /// Signs at the edge position `index` of A3 with the edge leaves of pattern `pattern`.
    fn at_edge(index: u32, pattern: usize) -> Self {
        Signing::At {
            randomizer: random("randomizer", u64::from(index))[..N]
                .try_into()
                .unwrap(),
            index,
            leaves: edge_leaves(pattern),
        }
    }
}

/// The running dump executable and its output.
struct Dump {
    child: Child,
    lines: Lines<BufReader<ChildStdout>>,
}

impl Dump {
    fn spawn(args: &[String]) -> Self {
        let path = std::env::var_os(DUMP).unwrap_or_else(|| {
            panic!(
                "{DUMP} is not set. Check A4 compares with the Lean dump: run `lake build \
                 tracedump` in fv/ and set {DUMP} to fv/.lake/build/bin/tracedump"
            )
        });
        let mut child = Command::new(&path)
            .args(args)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap_or_else(|error| panic!("cannot run {DUMP}={path:?}: {error}"));
        let lines = BufReader::with_capacity(1 << 20, child.stdout.take().unwrap()).lines();
        Dump { child, lines }
    }

    /// The next line, or `None` at the end of the output.
    fn next(&mut self) -> Option<String> {
        self.lines
            .next()
            .map(|line| line.expect("the dump's output is text"))
    }
}

impl Drop for Dump {
    fn drop(&mut self) {
        // Stops a dump that a failed comparison left running; a finished one has exited.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// What the comparisons of one test covered.
#[derive(Default)]
struct Totals {
    /// Calls compared in order.
    in_order: usize,
    /// Hypertree parents compared as a multiset.
    parents: usize,
    /// Calls of the specification's top-tree rebuilds, compared with key generation's.
    rebuilt: usize,
}

/// The comparison of the Rust calls with the dump's, fed one Rust call at a time.
struct Comparison {
    dump: Dump,
    /// The operation being compared: `keygen` or the operation of a signature.
    op: String,
    /// Calls of this operation compared in order.
    in_order: usize,
    /// Hypertree parents of this operation: Rust's count less the specification's.
    parents: HashMap<String, i64>,
    /// The fingerprints of the calls of key generation outside `parents`, in order.
    keygen_calls: Vec<u64>,
    /// The hypertree parents of key generation.
    keygen_parents: Vec<String>,
    /// The first difference found. The comparison stops there.
    difference: Option<String>,
    totals: Totals,
}

impl Comparison {
    /// Reads the header of the next operation, which must be `op`.
    fn start(&mut self, op: &str) {
        let header = self.dump.next();
        assert_eq!(header.as_deref(), Some(format!("op {op}").as_str()));
        self.op = op.into();
        self.in_order = 0;
        // Each signature of the specification hashes the top tree's parents again.
        self.parents.clear();
        if op != "keygen" {
            for parent in &self.keygen_parents {
                *self.parents.entry(parent.clone()).or_default() += 1;
            }
        }
    }

    fn differ(&mut self, message: String) {
        self.difference
            .get_or_insert_with(|| format!("{}: {message}", self.op));
    }

    /// Compares one Rust call with the next call of the dump.
    fn rust(&mut self, point: Point<'_>) {
        if self.difference.is_some() {
            return;
        }
        let call = line(point);
        let keygen = self.op == "keygen";
        if is_parent(&call) {
            if keygen {
                self.keygen_parents.push(call.clone());
            }
            *self.parents.entry(call).or_default() += 1;
            return;
        }
        if keygen {
            self.keygen_calls.push(fingerprint(&call));
        }
        loop {
            let Some(lean) = self.dump.next() else {
                return self.differ("the dump ended".into());
            };
            if is_parent(&lean) {
                *self.parents.entry(lean).or_default() -= 1;
                continue;
            }
            if lean != call {
                let at = self.in_order;
                return self.differ(format!(
                    "call {at} in order differs\n  Rust:          {call}\n  specification: {lean}"
                ));
            }
            self.in_order += 1;
            return;
        }
    }

    /// Reads the rest of the operation from the dump, checks that it holds only what the
    /// comparison accounts for, and returns the line that ends it. Panics at the first
    /// difference.
    fn finish(&mut self) -> String {
        // A signature of the specification ends with key generation's calls after the seeds.
        let rebuild = match self.op.as_str() {
            "keygen" => 0..0,
            _ => SEED_CALLS..self.keygen_calls.len(),
        };
        let mut rebuilt = 0;
        let end = loop {
            let Some(lean) = self.dump.next() else {
                self.differ("the dump ended".into());
                break String::new();
            };
            if !is_call(&lean) {
                break lean;
            }
            if self.difference.is_some() {
                continue;
            }
            if is_parent(&lean) {
                *self.parents.entry(lean).or_default() -= 1;
            } else if rebuilt < rebuild.len()
                && self.keygen_calls[rebuild.start + rebuilt] == fingerprint(&lean)
            {
                rebuilt += 1;
            } else {
                let message = format!(
                    "the specification makes a call after Rust's {} calls in order and {} \
                     calls of the top tree's rebuild, which Rust does not make: {lean}",
                    self.in_order, rebuilt
                );
                self.differ(message);
            }
        };
        if rebuilt != rebuild.len() {
            let message = format!(
                "the specification rebuilt {rebuilt} of the {} calls of the top tree",
                rebuild.len()
            );
            self.differ(message);
        }
        let mut unmatched: Vec<(&String, &i64)> = self
            .parents
            .iter()
            .filter(|(_, &count)| count != 0)
            .collect();
        if !unmatched.is_empty() {
            unmatched.sort();
            let shown: Vec<String> = unmatched
                .iter()
                .take(4)
                .map(|(parent, count)| format!("  {count:+} {parent}"))
                .collect();
            let message = format!(
                "{} hypertree parents occur a different number of times (Rust less the \
                 specification):\n{}",
                unmatched.len(),
                shown.join("\n")
            );
            self.differ(message);
        }
        if let Some(difference) = &self.difference {
            panic!("A4: the Rust calls differ from the specification's in {difference}");
        }
        self.totals.in_order += self.in_order + rebuilt;
        self.totals.rebuilt += rebuilt;
        self.totals.parents += self.parents.len();
        end
    }
}

/// Generates a key of `mode` from the inputs that `label` derives, makes each of `signings`
/// with it, and compares every call with the dump. `stream` makes the dump write each call as
/// it happens, rather than log each operation in memory first.
fn compare(mode: KeyMode, label: &str, signings: &[Signing], stream: bool) {
    let started = Instant::now();
    let bytes = random(label, 0);
    let secret: [u8; 2 * N] = bytes[..2 * N].try_into().unwrap();
    let pk_seed: Node = bytes[2 * N..3 * N].try_into().unwrap();
    let ops: Vec<String> = signings.iter().map(Signing::op).collect();
    let mode_name = match mode {
        KeyMode::Regular => "regular",
        KeyMode::Custody => "custody",
    };
    let mut args = Vec::new();
    if stream {
        args.push("--stream".into());
    }
    args.extend([mode_name.into(), hex(&secret), hex(&pk_seed)]);
    args.extend(ops.iter().cloned());

    let comparison = Rc::new(RefCell::new(Comparison {
        dump: Dump::spawn(&args),
        op: String::new(),
        in_order: 0,
        parents: HashMap::new(),
        keygen_calls: Vec::new(),
        keygen_parents: Vec::new(),
        difference: None,
        totals: Totals::default(),
    }));
    let sink = Rc::clone(&comparison);
    let mut log = Log::transcribing(Box::new(move |point| sink.borrow_mut().rust(point)));

    // Key generation runs on this thread, the only one the log records.
    comparison.borrow_mut().start("keygen");
    let key = log
        .record(|| SigningKey::build(mode, &mut secret.clone(), pk_seed, || 1, Stopwatch::off).0);
    let public_key = key.public_key();
    let end = comparison.borrow_mut().finish();
    assert_eq!(end, format!("public-key {}", hex(&public_key)));

    for (signing, op) in signings.iter().zip(&ops) {
        comparison.borrow_mut().start(op);
        let signature = log.record(|| match signing {
            Signing::Message(message) => key.sign(message),
            Signing::At {
                randomizer,
                index,
                leaves,
            } => key.sign_digest(*randomizer, digest(*index, *leaves)),
        });
        let end = comparison.borrow_mut().finish();
        assert_eq!(end, format!("signature {}", hex(&signature)), "{op}");
        let valid = match signing {
            Signing::Message(message) => verify(&public_key, message, &signature),
            Signing::At { index, leaves, .. } => {
                verifies_at(&public_key, &digest(*index, *leaves), &signature)
            }
        };
        assert!(valid, "{op}: the signature does not verify");
    }

    let mut comparison = comparison.borrow_mut();
    assert_eq!(comparison.dump.next().as_deref(), Some("end"));
    let status = comparison.dump.child.wait().unwrap();
    assert!(status.success(), "the dump exited with {status}");

    let report = log.check();
    assert!(
        report.violations.is_empty(),
        "{} A2 violations, the first:\n{}",
        report.violation_count,
        report.violations.join("\n")
    );
    let totals = &comparison.totals;
    println!(
        "A4 {mode_name}: key generation and {} signatures equal the specification's: {} calls \
         in order ({} of them in the specification's top-tree rebuilds), {} distinct hypertree \
         parents as multisets, in {:.1} s",
        signings.len(),
        totals.in_order,
        totals.rebuilt,
        totals.parents,
        started.elapsed().as_secs_f64()
    );
}

/// The messages of the regular test: those of A2 and three random ones.
fn messages() -> Vec<Signing> {
    let mut messages = vec![Vec::new(), b"Zcash".to_vec(), vec![0xa5; 128]];
    messages.extend((0..3).map(|i| random_message("A4 message", i)));
    messages.into_iter().map(Signing::Message).collect()
}

#[test]
#[ignore = "needs the Lean dump: set BONSAI_TRACEDUMP (fv/plans/address-uniqueness.md, A4)"]
fn regular_signatures_make_the_calls_of_the_specification() {
    compare(KeyMode::Regular, "A4 regular", &messages(), false);
}

#[test]
#[ignore = "needs the Lean dump: set BONSAI_TRACEDUMP (fv/plans/address-uniqueness.md, A4)"]
fn regular_signatures_at_edge_positions_make_the_calls_of_the_specification() {
    let signings: Vec<Signing> = edge_positions(KeyMode::Regular)
        .into_iter()
        .enumerate()
        .map(|(pattern, index)| Signing::at_edge(index, pattern))
        .collect();
    compare(KeyMode::Regular, "A4 regular edges", &signings, false);
}

#[test]
#[ignore = "needs the Lean dump; compares 140 million calls: about 6 minutes and 3.5 GB"]
fn custody_signatures_make_the_calls_of_the_specification() {
    let mut signings = vec![Signing::Message(b"Zcash".to_vec())];
    signings.extend(
        [1 << 31, (1 << 31) - 1, u32::MAX]
            .into_iter()
            .enumerate()
            .map(|(pattern, index)| Signing::at_edge(index, pattern)),
    );
    compare(KeyMode::Custody, "A4 custody", &signings, true);
}
