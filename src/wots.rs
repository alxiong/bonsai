//! The one-time signature that each hypertree layer uses to sign the root below it.
//!
//! This is WOTS+C from SPHINCS+C. A plain WOTS+ signature adds checksum chains, so that
//! raising any digit forces another one down. Here the digits are a hash of the signed node
//! and a counter, and a signature is valid only if they add up to a fixed sum. Raising one
//! digit then also forces another down, with no checksum chains and a 4-byte counter.
use crate::hash::{bits, Hashes, Kind, Node, Position, Reader};
use crate::params::{
    N, WOTS_CHAINS, WOTS_COUNTER_BYTES, WOTS_DIGIT_BITS, WOTS_DIGIT_SUM, WOTS_LABEL,
    WOTS_LEADING_ZERO_BITS, WOTS_MAX_DIGIT,
};
use crate::primitive::blake2s_256;
#[cfg(feature = "sign")]
use crate::primitive::Prefixed;

pub(crate) type Digits = [u32; WOTS_CHAINS];

/// The digit of every chain for a signed node and a counter. A signature may use them only
/// if [`digit_sum`] gives [`WOTS_DIGIT_SUM`].
pub(crate) fn digits(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    counter: &[u8],
) -> (bool, Digits) {
    #[cfg(any(feature = "trace", test))]
    crate::trace::digits(&hashes.pk_seed, key, message, counter);
    let digest = digit_hash(&hashes.pk_seed, key, message, counter);
    let digits = core::array::from_fn(|chain| {
        bits(
            &digest,
            WOTS_LEADING_ZERO_BITS + chain * WOTS_DIGIT_BITS,
            WOTS_DIGIT_BITS,
        )
    });
    (bits(&digest, 0, WOTS_LEADING_ZERO_BITS) == 0, digits)
}

/// The digit hash: BLAKE2s-256 over the label, the public seed, the key's address, the signed
/// node and the counter.
fn digit_hash(seed: &Node, key: Position, message: &Node, counter: &[u8]) -> [u8; 32] {
    let address = key.address(Kind::WotsChain, [key.leaf, 0, 0]);
    blake2s_256(&[WOTS_LABEL, seed, &address, message, counter])
}

pub(crate) fn digit_sum(digits: &Digits) -> u32 {
    let mut sum = 0;
    let mut chain = 0;
    while chain < WOTS_CHAINS {
        sum += digits[chain];
        chain += 1;
    }
    sum
}

// The mask-based search reads three-bit digits from five big-endian words.
#[cfg(feature = "sign")]
const _: () = assert!(
    WOTS_DIGIT_BITS == 3 && WOTS_LEADING_ZERO_BITS + WOTS_CHAINS * WOTS_DIGIT_BITS <= 5 * 32
);

/// The digit hash of one signed node with the counter left open. The 82-byte prefix (label,
/// public seed, address and node) includes the first full block and part of the final one.
#[cfg(feature = "sign")]
pub(crate) struct DigitSearch(Prefixed);

#[cfg(feature = "sign")]
impl DigitSearch {
    pub(crate) fn new(pk_seed: &Node, key: Position, message: &Node) -> Self {
        let address = key.address(Kind::WotsChain, [key.leaf, 0, 0]);
        Self(Prefixed::new(&[WOTS_LABEL, pk_seed, &address, message]))
    }

    /// Whether the leading bit of the digit hash for `counter` is clear, the sum of its digits,
    /// and its first 20 bytes as five big-endian words.
    pub(crate) fn try_counter(&self, counter: &[u8; WOTS_COUNTER_BYTES]) -> (bool, u32, [u32; 5]) {
        #[cfg(feature = "trace")]
        crate::trace::count_digits();
        let digest = self.0.finish(counter);
        // The protocol reads digest bytes most significant bit first.
        let words = core::array::from_fn(|i| {
            u32::from_be_bytes([
                digest[4 * i],
                digest[4 * i + 1],
                digest[4 * i + 2],
                digest[4 * i + 3],
            ])
        });
        let clear = words[0] >> (32 - WOTS_LEADING_ZERO_BITS) == 0;
        (clear, sum_of_digits(&words), words)
    }
}

/// The first counter from zero upward whose digit hash `accept` takes, given whether the
/// leading bit is clear and the digit sum, with the words of that digit hash. The search runs
/// in order on one thread. Panics when no counter is accepted.
#[cfg(feature = "sign")]
pub(crate) fn first_counter(
    pk_seed: &Node,
    key: Position,
    message: &Node,
    accept: impl Fn(bool, u32) -> bool,
) -> (u32, [u32; 5]) {
    let search = DigitSearch::new(pk_seed, key, message);
    let mut counter = 0u32;
    loop {
        let (clear, sum, words) = search.try_counter(&counter.to_be_bytes());
        #[cfg(test)]
        crate::log::digit_hash(
            pk_seed,
            key,
            message,
            &counter.to_be_bytes(),
            Some((clear && sum == WOTS_DIGIT_SUM, &words)),
        );
        if accept(clear, sum) {
            return (counter, words);
        }
        assert!(counter < u32::MAX, "one-time counter exhausted");
        counter += 1;
    }
}

/// The smallest counter whose digit hash of `message` qualifies under the one-time key at
/// `key`, with the leading bit clear and the digits at the required sum, and the digits of that
/// digit hash. An honest signer always signs with this counter: a one-time key that released a
/// second set of digits would be close to forgeable. Panics when no counter qualifies.
#[cfg(feature = "sign")]
pub(crate) fn smallest_counter(pk_seed: &Node, key: Position, message: &Node) -> (u32, Digits) {
    let accept = |clear, sum| clear && sum == WOTS_DIGIT_SUM;
    let (counter, words) = first_counter(pk_seed, key, message, accept);
    (counter, digits_from_words(&words))
}

/// One mask per state word, marking bit `offset` (0 for the weight-4 bit, 2 for weight 1) of
/// every digit, bits numbered from the most significant bit of the first word. Only the check
/// of [`DIGIT_BIT_MASKS`] calls it, which Rust 1.87 does not count as a use.
#[cfg(feature = "sign")]
#[allow(dead_code)]
const fn digit_bit_masks(offset: usize) -> [u32; 5] {
    let mut masks = [0; 5];
    let mut chain = 0;
    while chain < WOTS_CHAINS {
        let bit = WOTS_LEADING_ZERO_BITS + chain * WOTS_DIGIT_BITS + offset;
        masks[bit / 32] |= 1 << (31 - bit % 32);
        chain += 1;
    }
    masks
}

/// The masks of the weight-4, weight-2 and weight-1 bit of every digit, as [`digit_bit_masks`]
/// computes them. They are written out so that the refinement proof reads them as constants.
#[cfg(feature = "sign")]
const DIGIT_BIT_MASKS: [[u32; 5]; 3] = [
    [
        0x4924_9249,
        0x2492_4924,
        0x9249_2492,
        0x4924_9249,
        0x2492_4924,
    ],
    [
        0x2492_4924,
        0x9249_2492,
        0x4924_9249,
        0x2492_4924,
        0x9249_2492,
    ],
    [
        0x1249_2492,
        0x4924_9249,
        0x2492_4924,
        0x9249_2492,
        0x4924_9249,
    ],
];

// The written masks are the computed ones.
#[cfg(feature = "sign")]
const _: () = {
    let mut offset = 0;
    while offset < 3 {
        let masks = digit_bit_masks(offset);
        let mut word = 0;
        while word < 5 {
            assert!(DIGIT_BIT_MASKS[offset][word] == masks[word]);
            word += 1;
        }
        offset += 1;
    }
};

/// The number of set bits, as `u32::count_ones`. The compiler recognizes these steps and emits
/// the same code for both. The refinement proof reads the steps.
#[cfg(feature = "sign")]
fn count_ones(x: u32) -> u32 {
    let x = x - ((x >> 1) & 0x5555_5555);
    let x = (x & 0x3333_3333) + ((x >> 2) & 0x3333_3333);
    let x = (x + (x >> 4)) & 0x0f0f_0f0f;
    x.wrapping_mul(0x0101_0101) >> 24
}

/// The digit sum read from the state words. A digit adds 4, 2 and 1 for its three bits, so the
/// sum is a weighted count of the set bits under three masks.
#[cfg(feature = "sign")]
fn sum_of_digits(words: &[u32; 5]) -> u32 {
    let mut sum = 0;
    for index in 0..5 {
        let word = words[index];
        sum += 4 * count_ones(word & DIGIT_BIT_MASKS[0][index])
            + 2 * count_ones(word & DIGIT_BIT_MASKS[1][index])
            + count_ones(word & DIGIT_BIT_MASKS[2][index]);
    }
    sum
}

/// Bit `bit` of the state words, numbered from the most significant bit of the first word.
#[cfg(feature = "sign")]
fn word_bit(words: &[u32; 5], bit: usize) -> u32 {
    words[bit / 32] >> (31 - bit % 32) & 1
}

/// The digits held in the state words, as [`digits`] reads them from the digest.
#[cfg(feature = "sign")]
pub(crate) fn digits_from_words(words: &[u32; 5]) -> Digits {
    core::array::from_fn(|chain| {
        let start = WOTS_LEADING_ZERO_BITS + chain * WOTS_DIGIT_BITS;
        (word_bit(words, start) << 2)
            | (word_bit(words, start + 1) << 1)
            | word_bit(words, start + 2)
    })
}

/// Advances one chain value from step `from` to step `to`.
pub(crate) fn chain(
    hashes: &Hashes,
    key: Position,
    chain: usize,
    mut value: Node,
    from: u32,
    to: u32,
) -> Node {
    for step in from..to {
        value = hashes.f(
            key.address(Kind::WotsChain, [key.leaf, chain as u32, step]),
            &value,
        );
    }
    value
}

pub(crate) fn compress_endpoints(
    hashes: &Hashes,
    key: Position,
    endpoints: &[Node; WOTS_CHAINS],
) -> Node {
    hashes.t(
        key.address(Kind::WotsPublicKey, [key.leaf, 0, 0]),
        endpoints,
    )
}

/// Walks every chain value in `signature` to its end and returns the one-time public key
/// (a hypertree leaf). Does not check the digit sum.
pub(crate) fn public_key_from_digits(
    hashes: &Hashes,
    key: Position,
    digits: &Digits,
    signature: &mut Reader,
) -> Node {
    let mut endpoints = [[0; N]; WOTS_CHAINS];
    for index in 0..WOTS_CHAINS {
        endpoints[index] = chain(
            hashes,
            key,
            index,
            signature.node(),
            digits[index],
            WOTS_MAX_DIGIT,
        );
    }
    compress_endpoints(hashes, key, &endpoints)
}

/// Recovers the one-time public key from a signature over `message`, or `None` when the
/// digits do not add up to the required sum.
pub(crate) fn public_key_from_signature(
    hashes: &Hashes,
    key: Position,
    message: &Node,
    signature: &mut Reader,
) -> Option<Node> {
    let (clear, digits) = digits(hashes, key, message, signature.take(WOTS_COUNTER_BYTES));
    if clear && digit_sum(&digits) == WOTS_DIGIT_SUM {
        Some(public_key_from_digits(hashes, key, &digits, signature))
    } else {
        None
    }
}
