//! The address checks A1 to A4 of `fv/plans/address-uniqueness.md`.
//!
//! - A1: each address helper is injective on the fields it encodes. The Kani harnesses under
//!   `cfg(kani)` prove it for all inputs (`cargo kani`). The unit tests check the same
//!   properties on edge values and a deterministic sample.
//! - A2: the address log of `src/log.rs` records key generation and a batch of signatures, with
//!   verification of each, and `Log::check` finds no violation.
//! - A3: the same at chosen positions: the first and last leaf of every layer and every FORS
//!   tree, each pruning boundary of a regular key, position 0, `2^32 - 1` and bit 31 for a
//!   custody key, and a deterministic random sweep over positions and messages.
//! - A4: the calls that the address log records equal those of the Lean specification, in
//!   `differential.rs`.
use crate::hash::{Kind, Position};
use crate::params::HEIGHTS;

/// Every address type, by its type number.
const KINDS: [Kind; 7] = [
    Kind::WotsChain,
    Kind::WotsPublicKey,
    Kind::Tree,
    Kind::Fors,
    Kind::ForsRoots,
    Kind::WotsSecret,
    Kind::ForsSecret,
];

#[cfg(kani)]
mod proofs {
    use super::{Kind, Position, HEIGHTS, KINDS};

    fn any_position() -> Position {
        let layer: usize = kani::any();
        kani::assume(layer < HEIGHTS.len());
        Position {
            layer,
            tree: kani::any(),
            leaf: kani::any(),
        }
    }

    fn any_kind() -> Kind {
        let number: usize = kani::any();
        kani::assume(number < KINDS.len());
        KINDS[number]
    }

    /// `Position::address` is injective on (layer, tree, kind, words). It does not read the
    /// leaf, which both inputs share.
    #[kani::proof]
    fn address_is_injective() {
        let (a, b) = (any_position(), any_position());
        kani::assume(a.leaf == b.leaf);
        let (a_kind, b_kind) = (any_kind(), any_kind());
        let (a_words, b_words): ([u32; 3], [u32; 3]) = (kani::any(), kani::any());
        if a.address(a_kind, a_words) == b.address(b_kind, b_words) {
            assert!(a.layer == b.layer && a.tree == b.tree);
            assert!(a_kind as u8 == b_kind as u8 && a_words == b_words);
        }
    }

    /// `Position::tree_node` is injective on (layer, tree, height, index), whatever the leaves
    /// of the two inputs.
    #[kani::proof]
    fn tree_node_is_injective() {
        let (a, b) = (any_position(), any_position());
        let (a_height, a_index, b_height, b_index) =
            (kani::any(), kani::any(), kani::any(), kani::any());
        if a.tree_node(a_height, a_index) == b.tree_node(b_height, b_index) {
            assert!(a.layer == b.layer && a.tree == b.tree);
            assert!(a_height == b_height && a_index == b_index);
        }
    }

    /// `Position::tree_node` ignores the leaf.
    #[kani::proof]
    fn tree_node_ignores_the_leaf() {
        let a = any_position();
        let b = Position {
            leaf: kani::any(),
            ..a
        };
        let (height, index) = (kani::any(), kani::any());
        assert!(a.tree_node(height, index) == b.tree_node(height, index));
    }

    /// `Position::fors_node` is injective on (layer, tree, leaf, height, index).
    #[kani::proof]
    fn fors_node_is_injective() {
        let (a, b) = (any_position(), any_position());
        let (a_height, a_index, b_height, b_index) =
            (kani::any(), kani::any(), kani::any(), kani::any());
        if a.fors_node(a_height, a_index) == b.fors_node(b_height, b_index) {
            assert!(a.layer == b.layer && a.tree == b.tree && a.leaf == b.leaf);
            assert!(a_height == b_height && a_index == b_index);
        }
    }

    /// `Position::new` splits an index into a tree and a leaf below the layer's width that
    /// join back to the index, so it is injective too.
    #[kani::proof]
    fn position_round_trips() {
        let layer: usize = kani::any();
        kani::assume(layer < HEIGHTS.len());
        let index: u32 = kani::any();
        let position = Position::new(layer, index);
        let height = HEIGHTS[layer];
        assert!(position.layer == layer);
        assert!(u64::from(position.leaf) < 1 << height);
        assert!(
            (u64::from(position.tree) << height) | u64::from(position.leaf) == u64::from(index)
        );
    }
}

#[cfg(test)]
mod injectivity {
    use super::{Kind, Position, HEIGHTS, KINDS};
    use crate::hash::Address;
    use blake2::{Blake2b512, Digest};
    use std::{vec, vec::Vec};

    /// Reads an address back into (layer, tree, type, words) by the layout of section 3 of
    /// `docs/spec.md`. A helper that this inverts is injective on the inputs it was given.
    fn decode(address: &Address) -> (u8, u64, u8, [u32; 3]) {
        let word = |at: usize| u32::from_be_bytes(address[at..at + 4].try_into().unwrap());
        (
            address[0],
            u64::from_be_bytes(address[1..9].try_into().unwrap()),
            address[9],
            [word(10), word(14), word(18)],
        )
    }

    /// 32-bit values to test with: every single bit, every low mask, every boundary of a layer
    /// or FORS width, and a deterministic sample.
    fn values() -> Vec<u32> {
        let mut values = vec![
            0,
            u32::MAX,
            0x8000_0000,
            0x7fff_ffff,
            0xfe00_8080,
            0x01ff_7f7f,
        ];
        for bit in 0..32 {
            values.extend([1 << bit, (1 << bit) - 1, !(1u32 << bit)]);
        }
        for bit in [7, 8, 9, 10, 16] {
            values.extend([(1 << bit) + 1, (1 << bit) - 2]);
        }
        values.extend((0..64u32).map(|i| {
            let digest = Blake2b512::new()
                .chain_update(b"A1 sample")
                .chain_update(i.to_be_bytes())
                .finalize();
            u32::from_be_bytes(digest[..4].try_into().unwrap())
        }));
        values
    }

    /// `Position::address` writes every field where the specification puts it, so it is
    /// injective on (layer, tree, kind, words). Each field takes every test value while the
    /// others take a few.
    #[test]
    fn addresses_decode_to_the_fields_they_encode() {
        let values = values();
        let few = [0, 1, u32::MAX, 0x8000_0000];
        for layer in 0..HEIGHTS.len() {
            for kind in KINDS {
                for &tree in &values {
                    for &a in &values {
                        for &b in &few {
                            for &c in &few {
                                for words in [[a, b, c], [b, a, c], [c, b, a]] {
                                    let position = Position {
                                        layer,
                                        tree,
                                        leaf: a ^ b,
                                    };
                                    assert_eq!(
                                        decode(&position.address(kind, words)),
                                        (layer as u8, u64::from(tree), kind as u8, words)
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// `tree_node` encodes (layer, tree, height, index) at type 2 and ignores the leaf.
    /// `fors_node` encodes (layer, tree, leaf, height, index) at type 3.
    #[test]
    fn tree_and_fors_nodes_decode_to_their_fields() {
        let values = values();
        let few = [0, 1, 0x3ff, u32::MAX];
        for layer in 0..HEIGHTS.len() {
            for &tree in &few {
                for &leaf in &values {
                    for &height in &values {
                        for &index in &few {
                            for (height, index) in [(height, index), (index, height)] {
                                let position = Position { layer, tree, leaf };
                                let (layer, tree) = (layer as u8, u64::from(tree));
                                assert_eq!(
                                    decode(&position.tree_node(height, index)),
                                    (layer, tree, Kind::Tree as u8, [0, height, index])
                                );
                                assert_eq!(
                                    decode(&position.fors_node(height, index)),
                                    (layer, tree, Kind::Fors as u8, [leaf, height, index])
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    /// `Position::new` splits every index into a leaf below the layer's width and a tree that
    /// join back to the index: every index below `2^20`, every index from `2^32 - 2^20`, and the
    /// test values.
    #[test]
    fn positions_join_back_to_their_index() {
        let indices = (0..1 << 20)
            .chain(u32::MAX - ((1 << 20) - 1)..=u32::MAX)
            .chain(values());
        for index in indices {
            for (layer, &height) in HEIGHTS.iter().enumerate() {
                let position = Position::new(layer, index);
                assert_eq!(position.layer, layer);
                assert!(u64::from(position.leaf) < 1 << height, "{index}");
                assert_eq!(
                    (u64::from(position.tree) << height) | u64::from(position.leaf),
                    u64::from(index)
                );
            }
        }
    }
}

#[cfg(all(test, feature = "sign"))]
mod differential;

#[cfg(all(test, feature = "sign"))]
mod log_checks {
    use crate::hash::{fold_path, Hashes, MessageDigest, Node, Position, Reader};
    use crate::log::{Log, Oracle, Report};
    use crate::params::{
        FORS_HEIGHT, FORS_TREES, HEIGHTS, LIVE_HEIGHTS, N, PRUNED_POSITION_BITS, PUBLIC_KEY_BYTES,
        SIGNATURE_BYTES,
    };
    use crate::trace::Stopwatch;
    use crate::{fors, verify, wots, KeyMode, SigningKey};
    use blake2::{Blake2b512, Digest};
    use std::{vec, vec::Vec};

    /// Deterministic random bytes: BLAKE2b-512 of a label and a counter.
    pub(super) fn random(label: &str, counter: u64) -> [u8; 64] {
        Blake2b512::new()
            .chain_update(label)
            .chain_update(counter.to_be_bytes())
            .finalize()
            .into()
    }

    fn random_u32(label: &str, counter: u64) -> u32 {
        u32::from_be_bytes(random(label, counter)[..4].try_into().unwrap())
    }

    /// Builds a key while recording its hash calls. Setup runs on one thread, because the log
    /// records only the calling thread. `tests::custody_case` checks that the number of
    /// workers does not change the key.
    fn recorded_key(log: &mut Log, mode: KeyMode, label: &str) -> SigningKey {
        let bytes = random(label, 0);
        let mut secret: [u8; 2 * N] = bytes[..2 * N].try_into().unwrap();
        let pk_seed: Node = bytes[2 * N..3 * N].try_into().unwrap();
        log.record(|| SigningKey::build(mode, &mut secret, pk_seed, || 1, Stopwatch::off).0)
    }

    /// Signs `message` and verifies the signature, recording both. Returns the signature's
    /// hypertree position.
    fn sign_message(log: &mut Log, key: &SigningKey, message: &[u8]) -> u32 {
        let public_key = key.public_key();
        let signature = log.record(|| key.sign(message));
        assert!(log.record(|| verify(&public_key, message, &signature)));
        crate::hash::message_digest(&signature[..N].try_into().unwrap(), &public_key, message).index
    }

    pub(super) fn digest(index: u32, fors_leaves: [u32; FORS_TREES]) -> MessageDigest {
        MessageDigest {
            fors_leaves,
            grind: 0,
            index,
        }
    }

    /// Signs at hypertree position `index` and FORS leaves `fors_leaves` with
    /// [`SigningKey::sign_digest`], and checks the signature against that digest, recording
    /// both.
    fn sign_at(log: &mut Log, key: &SigningKey, index: u32, fors_leaves: [u32; FORS_TREES]) {
        let public_key = key.public_key();
        let randomizer: Node = random("randomizer", u64::from(index))[..N]
            .try_into()
            .unwrap();
        let signature = log.record(|| key.sign_digest(randomizer, digest(index, fors_leaves)));
        assert!(
            log.record(|| verifies_at(&public_key, &digest(index, fors_leaves), &signature)),
            "position {index:#010x}"
        );
    }

    /// Whether `signature` is valid for `digest`: verification after the message digest.
    pub(super) fn verifies_at(
        public_key: &[u8; PUBLIC_KEY_BYTES],
        digest: &MessageDigest,
        signature: &[u8; SIGNATURE_BYTES],
    ) -> bool {
        let hashes = Hashes::new(&public_key[..N].try_into().unwrap());
        let mut signature = Reader(&signature[N..]);
        let mut signed = fors::public_key_from_signature(&hashes, digest, &mut signature);
        let mut index = digest.index;
        for (layer, height) in HEIGHTS.into_iter().enumerate() {
            let key = Position::new(layer, index);
            let Some(leaf) = wots::public_key_from_signature(&hashes, key, &signed, &mut signature)
            else {
                return false;
            };
            let path = signature.take(height * N);
            signed = fold_path(&hashes, leaf, key.leaf, path, |height, index| {
                key.tree_node(height, index)
            });
            index = key.tree;
        }
        signed[..] == public_key[N..]
    }

    /// Checks the log and asserts that it found no violation.
    fn assert_unique(log: &Log) -> Report {
        let report = log.check();
        assert!(
            report.violations.is_empty(),
            "{} violations, the first:\n{}",
            report.violation_count,
            report.violations.join("\n")
        );
        assert!(report.one_time_keys > 0);
        report
    }

    /// Asserts that the log recorded calls of every oracle in `oracles`.
    fn assert_called(report: &Report, oracles: &[Oracle]) {
        for oracle in oracles {
            assert!(report.calls.contains_key(oracle), "no {oracle:?} call");
        }
    }

    /// Every oracle a key of `mode` calls in key generation and signing.
    fn oracles(mode: KeyMode) -> &'static [Oracle] {
        use Oracle::*;
        match mode {
            KeyMode::Regular => &[
                F, H, T, Digits, Message, Digest, Parameters, Seeds, Randomizer, Sibling,
            ],
            KeyMode::Custody => &[
                F, H, T, Digits, Message, Digest, Parameters, Seeds, Randomizer,
            ],
        }
    }

    /// The largest leaf a key of `mode` signs with at `layer`.
    fn last_leaf(mode: KeyMode, layer: usize) -> u32 {
        match mode {
            KeyMode::Regular => (1 << LIVE_HEIGHTS[layer]) - 1,
            KeyMode::Custody => (1 << HEIGHTS[layer]) - 1,
        }
    }

    /// Every position whose leaf is the first or the last that a key of `mode` signs with, in
    /// every layer. For a regular key the last leaf is the last before the pruning boundary.
    /// Custody adds the positions with only bit 31 set and with every bit but bit 31.
    pub(super) fn edge_positions(mode: KeyMode) -> Vec<u32> {
        let mut positions = vec![0];
        let mut shift = 0;
        for (layer, height) in HEIGHTS.into_iter().enumerate() {
            let last = last_leaf(mode, layer) << shift;
            positions = positions
                .into_iter()
                .flat_map(|index| [index, index | last])
                .collect();
            shift += height;
        }
        if mode == KeyMode::Custody {
            positions.extend([1 << 31, (1 << 31) - 1]);
            assert!(positions.contains(&u32::MAX));
        }
        positions
    }

    /// FORS leaves: the first in every tree, the last in every tree, and alternating.
    pub(super) fn edge_leaves(pattern: usize) -> [u32; FORS_TREES] {
        let last = (1 << FORS_HEIGHT) - 1;
        core::array::from_fn(|tree| match pattern % 4 {
            0 => 0,
            1 => last,
            2 => [0, last][tree % 2],
            _ => [last, 0][tree % 2],
        })
    }

    /// A random position that a key of `mode` signs at.
    fn random_position(mode: KeyMode, label: &str, counter: u64) -> u32 {
        let index = random_u32(label, counter);
        match mode {
            KeyMode::Regular => index & !PRUNED_POSITION_BITS,
            KeyMode::Custody => index,
        }
    }

    fn random_leaves(label: &str, counter: u64) -> [u32; FORS_TREES] {
        let bytes = random(label, counter);
        core::array::from_fn(|tree| {
            u32::from(u16::from_be_bytes([bytes[2 * tree], bytes[2 * tree + 1]]))
                & ((1 << FORS_HEIGHT) - 1)
        })
    }

    pub(super) fn random_message(label: &str, counter: u64) -> Vec<u8> {
        let bytes = random(label, counter);
        let length = usize::from(bytes[0]) % 64 + usize::from(bytes[1] % 4) * 64;
        (0..length)
            .map(|i| bytes[i % 64] ^ (i / 64) as u8)
            .collect()
    }

    /// A2: key generation, then a batch of signatures, each verified. The first message is
    /// signed twice. Signing at its position with the bottom leaf changed, and with the middle
    /// leaf changed, passes through the same one-time keys above, so each of them signs again.
    fn key_generation_and_signing(mode: KeyMode) {
        let mut log = Log::default();
        let key = recorded_key(&mut log, mode, "A2");
        let mut messages: Vec<Vec<u8>> = vec![Vec::new(), b"Zcash".to_vec(), vec![0xa5; 128]];
        messages.extend((0..3).map(|i| random_message("A2 message", i)));
        let first = sign_message(&mut log, &key, &messages[0]);
        for message in &messages {
            sign_message(&mut log, &key, message);
        }
        sign_at(&mut log, &key, first ^ 1, random_leaves("A2 leaves", 0));
        sign_at(
            &mut log,
            &key,
            first ^ (1 << HEIGHTS[0]),
            random_leaves("A2 leaves", 1),
        );
        let report = assert_unique(&log);
        assert_called(&report, oracles(mode));
        assert!(report.shared_one_time_keys >= 3);
        assert!(report.released_counters >= 3 * (messages.len() + 3));
    }

    /// A3: signing at the edge positions of `mode`, each with one of the edge FORS leaves.
    fn edge_positions_signing(mode: KeyMode) {
        let mut log = Log::default();
        let key = recorded_key(&mut log, mode, "A3 edges");
        for (i, index) in edge_positions(mode).into_iter().enumerate() {
            sign_at(&mut log, &key, index, edge_leaves(i));
        }
        let report = assert_unique(&log);
        assert!(report.shared_one_time_keys >= 2);
    }

    /// A3: signing at `positions` random positions and leaves, and `messages` random messages.
    fn random_signing(mode: KeyMode, positions: u64, messages: u64) {
        let mut log = Log::default();
        let key = recorded_key(&mut log, mode, "A3 sweep");
        for i in 0..positions {
            let index = random_position(mode, "A3 position", i);
            sign_at(&mut log, &key, index, random_leaves("A3 leaves", i));
        }
        for i in 0..messages {
            sign_message(&mut log, &key, &random_message("A3 message", i));
        }
        assert_called(&assert_unique(&log), oracles(mode));
    }

    #[test]
    fn regular_key_generation_and_signing_give_each_address_one_input() {
        key_generation_and_signing(KeyMode::Regular);
    }

    #[test]
    #[ignore = "records a full custody top tree: about 30 s and 7 GB of memory"]
    fn custody_key_generation_and_signing_give_each_address_one_input() {
        key_generation_and_signing(KeyMode::Custody);
    }

    #[test]
    fn regular_signing_at_edge_positions_gives_each_address_one_input() {
        edge_positions_signing(KeyMode::Regular);
    }

    #[test]
    #[ignore = "records a full custody top tree: about 30 s and 7 GB of memory"]
    fn custody_signing_at_edge_positions_gives_each_address_one_input() {
        edge_positions_signing(KeyMode::Custody);
    }

    #[test]
    fn regular_signing_at_random_positions_gives_each_address_one_input() {
        random_signing(KeyMode::Regular, 8, 4);
    }

    #[test]
    #[ignore = "a long sweep: about 20 s and 4 GB of memory"]
    fn regular_signing_at_many_random_positions_gives_each_address_one_input() {
        random_signing(KeyMode::Regular, 100, 25);
    }

    #[test]
    #[ignore = "records a full custody top tree: about 30 s and 7 GB of memory"]
    fn custody_signing_at_random_positions_gives_each_address_one_input() {
        random_signing(KeyMode::Custody, 16, 4);
    }
}
