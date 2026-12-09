//! The constant-time check of key generation and signing under valgrind memcheck, in the style of
//! ctgrind. Only test builds have it. `tests/ctgrind/run.sh` runs its two tests under valgrind;
//! outside valgrind every client request is a no-op, and the tests only exercise the hooks.
//!
//! The tests mark the 40-byte secret K undefined before key generation, and mark undefined again
//! the tag from which `derive_secrets` cuts SK.seed and SK.prf, so that both seeds of the key are
//! undefined however memcheck propagates K through BLAKE2b. Memcheck then reports every
//! conditional branch and every memory address that depends on a value computed from them.
//!
//! A value that the leakage statement LEAK makes public (`fv/plans/side-channels.md`,
//! `Bonsai/Leakage.lean`) is marked defined where it becomes public, and no other value is. By
//! `observation_sign`, the trace of a run of `sign` is `leak H mode pk M σ r`: a function of the
//! public key, the message, the signature and the number `r` of rejected randomizer candidates,
//! through the fields of `Shape` (mode, message size, `rejected`, `J`, `forsIndices`, `counters`,
//! `digits`). The declassification points, each a claim that the value is public:
//!
//! - **D1, the public key root.** `pk` is an argument of `leak`. The test marks the copy that
//!   [`SigningKey::public_key`] returns defined. The key's own copy is read next by the message
//!   digest of the first randomizer candidate (`SigningKey::public_key` and that digest are its
//!   only readers), and [`message_digest`] marks it defined there.
//! - **D2, the accepted randomizer.** It is the first field of `σ`. [`message_digest`] marks it
//!   defined before its digest is computed, so the digest, a function of R, `pk` and M, is
//!   defined too. `shape` reads `J` and `forsIndices` from this digest.
//! - **D3, the outcome of the live test of each rejected randomizer candidate.** Their number is
//!   `Shape.rejected`. The test branches once on it in `SigningKey::randomizer` (`sign.rs`); the
//!   suppression `rejected-randomizer` of `tests/ctgrind/declassify.supp` allows that branch.
//! - **D4, the outcome of the `qualifies` test of each digit hash, and the words of the one that
//!   qualifies.** The number of tests in each layer is `Shape.counters` plus one, and the words
//!   are the clear leading bit and `Shape.digits`. The branch on the outcome in
//!   `wots::first_counter` (`wots.rs`) is allowed by the suppression `digit-hash-outcome`, and
//!   [`digit_search`] marks the words of the qualifying digit hash defined.
//! - **D5, the signature.** `σ` is an argument of `leak`. The test marks the bytes that
//!   [`SigningKey::sign`] returns defined. The signer writes them into a buffer that it reads
//!   only to return them, so this is where they are first read.
//!
//! The run script checks that each suppression matched as often as the test counts: D3 once per
//! rejected candidate and D4 once per digit hash. A second branch on the bits of a rejected value
//! would raise the count. The hooks are called from the address log, `src/log.rs`.
#![allow(unsafe_code)]

use crate::hash::{bits, message_hash, truncate, Node};
use crate::params::{
    FORS_HEIGHT, FORS_TREES, GRIND_BITS, N, PRUNED_POSITION_BITS, PUBLIC_KEY_BYTES, TOTAL_HEIGHT,
};
use crate::{verify, KeyMode, SigningKey};
use core::cell::RefCell;
use std::{println, vec::Vec};

/// Valgrind client requests: the instruction sequence of `valgrind.h` that valgrind recognizes
/// and that does nothing on the processor.
mod request {
    /// `VG_USERREQ__RUNNING_ON_VALGRIND`.
    const RUNNING_ON_VALGRIND: usize = 0x1001;
    /// `VG_USERREQ__COUNT_ERRORS`.
    const COUNT_ERRORS: usize = 0x1201;
    /// `VG_USERREQ__MAKE_MEM_UNDEFINED` of `memcheck.h`: `VG_USERREQ_TOOL_BASE('M','C') + 1`.
    const MAKE_MEM_UNDEFINED: usize = 0x4d43_0001;
    /// `VG_USERREQ__MAKE_MEM_DEFINED`: `VG_USERREQ_TOOL_BASE('M','C') + 2`.
    const MAKE_MEM_DEFINED: usize = 0x4d43_0002;

    /// Sends `request` with its arguments; returns `default` outside valgrind.
    #[cfg(target_arch = "x86_64")]
    fn send(default: usize, request: usize, arg1: usize, arg2: usize) -> usize {
        let args = [request, arg1, arg2, 0, 0, 0];
        let mut result = default;
        // SAFETY: the four rotations turn rdi by 128 bits in total and `xchg rbx, rbx` swaps a
        // register with itself, so the sequence changes no register but the flags. Valgrind
        // reads the six words at rax and writes its answer to rdx. The answer changes the
        // definedness that memcheck tracks, never the contents of memory.
        unsafe {
            core::arch::asm!(
                "rol rdi, 3",
                "rol rdi, 13",
                "rol rdi, 61",
                "rol rdi, 51",
                "xchg rbx, rbx",
                inout("rdx") result,
                in("rax") args.as_ptr(),
                options(nostack),
            );
        }
        result
    }

    /// Other targets have no client requests.
    #[cfg(not(target_arch = "x86_64"))]
    fn send(default: usize, _request: usize, _arg1: usize, _arg2: usize) -> usize {
        default
    }

    pub(super) fn running_on_valgrind() -> bool {
        send(0, RUNNING_ON_VALGRIND, 0, 0) != 0
    }

    /// Errors memcheck has reported so far, suppressed ones not counted.
    pub(super) fn errors() -> usize {
        send(0, COUNT_ERRORS, 0, 0)
    }

    /// Marks the `len` bytes at `start` undefined. Only their definedness changes.
    pub(super) fn undefined(start: *const u8, len: usize) {
        send(0, MAKE_MEM_UNDEFINED, start as usize, len);
    }

    /// Marks the `len` bytes at `start` defined. Only their definedness changes.
    pub(super) fn defined(start: *const u8, len: usize) {
        send(0, MAKE_MEM_DEFINED, start as usize, len);
    }
}

/// Marks the bytes of `value` undefined in memory.
fn undefined<T: ?Sized>(value: &T) {
    request::undefined((value as *const T).cast(), core::mem::size_of_val(value));
}

/// A copy of `value` that memcheck treats as undefined, read back from memory as in
/// [`declassified`].
fn classified<T: Copy>(value: T) -> T {
    let mut copy = value;
    request::undefined((&raw mut copy).cast(), core::mem::size_of::<T>());
    // SAFETY: `copy` is a valid, initialized local.
    unsafe { core::ptr::read_volatile(&raw const copy) }
}

/// Marks the bytes of `value` defined in memory. A copy that the compiler keeps in a register
/// keeps its definedness, so this suits only memory that the signer reads after the hook.
fn defined<T: ?Sized>(value: &T) {
    request::defined((value as *const T).cast(), core::mem::size_of_val(value));
}

/// A copy of `value` that memcheck treats as defined. The request takes the copy's address as
/// mutable, and the copy is read back from memory.
fn declassified<T: Copy>(value: T) -> T {
    let mut copy = value;
    request::defined((&raw mut copy).cast(), core::mem::size_of::<T>());
    // SAFETY: `copy` is a valid, initialized local.
    unsafe { core::ptr::read_volatile(&raw const copy) }
}

/// What the hooks saw while a test signs.
struct Check {
    mode: KeyMode,
    /// The randomizers marked defined (D2).
    accepted: Vec<Node>,
    /// Randomizer candidates whose live test failed (D3).
    rejected: usize,
    /// Digit hashes of the counter search (D4).
    digit_hashes: usize,
    /// Digit hashes that qualified, whose words are marked defined (D4).
    qualified: usize,
}

std::thread_local! {
    static CHECK: RefCell<Option<Check>> = const { RefCell::new(None) };
}

fn with_check(f: impl FnOnce(&mut Check)) {
    CHECK.with(|check| {
        if let Some(check) = check.borrow_mut().as_mut() {
            f(check);
        }
    });
}

/// Hook of `derive_secrets`: `tag` holds SK.seed or SK.prf in its first 20 bytes.
pub(crate) fn seed_tag(tag: &[u8; 64]) {
    with_check(|_| undefined(tag));
}

/// Hook of `message_digest`, before it hashes: D1 and D2. The live test is the one of
/// `SigningKey::randomizer`, evaluated here on a declassified copy to choose what to mark: the
/// copy enters nothing that the signer computes.
pub(crate) fn message_digest(
    randomizer: &Node,
    public_key: &[u8; PUBLIC_KEY_BYTES],
    message: &[u8],
) {
    with_check(|check| {
        // D1: the public key root, at its first read after key generation.
        defined(&public_key[N..]);
        let candidate = declassified(*randomizer);
        let digest = message_hash(&candidate, public_key, message);
        let fors_bits = FORS_TREES * FORS_HEIGHT;
        let grind = bits(&digest, fors_bits + TOTAL_HEIGHT, GRIND_BITS);
        let index = bits(&digest, fors_bits, TOTAL_HEIGHT);
        let live = grind == 0
            && (matches!(check.mode, KeyMode::Custody) || index & PRUNED_POSITION_BITS == 0);
        if live {
            // D2: the accepted randomizer is the first field of σ.
            defined(randomizer);
            check.accepted.push(candidate);
        } else {
            check.rejected += 1;
        }
    });
}

/// Hook of the counter search, before it branches on `qualified`: D4.
pub(crate) fn digit_search(qualified: bool, words: &[u32; 5]) {
    with_check(|check| {
        check.digit_hashes += 1;
        if declassified(qualified) {
            // D4: the 160 bits of a qualifying digit hash are its clear leading bit and the 53
            // digits of the shape.
            defined(words);
            check.qualified += 1;
        }
    });
}

/// Builds a key of `mode` from an undefined secret, signs each message, checks that each accepted
/// randomizer is the first field of its signature, and verifies the signatures with defined
/// inputs. Under valgrind, fails if memcheck reported an error that no suppression allows.
fn check(mode: KeyMode, messages: &[&[u8]]) {
    // K, undefined.
    let secret = classified(core::array::from_fn(|i| (i as u8).wrapping_mul(37) ^ 0x5c));
    let pk_seed: Node = core::array::from_fn(|i| 0xa0 ^ i as u8);
    let start = |check: Check| CHECK.with(|cell| *cell.borrow_mut() = Some(check));
    start(Check {
        mode,
        accepted: Vec::new(),
        rejected: 0,
        digit_hashes: 0,
        qualified: 0,
    });
    let key = SigningKey::from_seed(mode, secret, pk_seed);
    // D1: the public key that key generation outputs.
    let public_key = declassified(key.public_key());
    let mut signatures = Vec::new();
    let (mut rejected, mut digit_hashes) = (0, 0);
    for message in messages {
        // D5: the signature.
        let signature = declassified(key.sign(message));
        let check = CHECK
            .with(|cell| cell.borrow_mut().take())
            .expect("checking");
        assert_eq!(
            check.accepted,
            [truncate(&signature)],
            "the randomizer of σ"
        );
        assert_eq!(check.qualified, 3, "one qualifying digit hash per layer");
        rejected += check.rejected;
        digit_hashes += check.digit_hashes;
        start(Check {
            accepted: Vec::new(),
            rejected: 0,
            digit_hashes: 0,
            qualified: 0,
            ..check
        });
        signatures.push(signature);
    }
    CHECK.with(|cell| cell.borrow_mut().take());
    drop(key);
    for (message, signature) in messages.iter().zip(&signatures) {
        assert!(verify(&public_key, message, signature));
    }
    // The run script compares these counts with those of the suppressions.
    println!("ctgrind: rejected-randomizer {rejected}");
    println!("ctgrind: digit-hash-outcome {digit_hashes}");
    if request::running_on_valgrind() {
        assert_eq!(request::errors(), 0, "memcheck reported the errors above");
    }
}

/// Outside valgrind, the test checks only the hooks.
#[test]
fn regular_key() {
    check(
        KeyMode::Regular,
        &[b"ctgrind regular one", b"ctgrind regular two"],
    );
}

#[test]
#[ignore = "builds a custody key; tests/ctgrind/run.sh runs it under valgrind"]
fn custody_key() {
    check(KeyMode::Custody, &[b"ctgrind custody"]);
}
