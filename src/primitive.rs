//! The BLAKE2 calls that verification makes, and those of the signer's counter search, derived
//! siblings, randomizer search and seed derivation, and the wipe of a secret. This module is the
//! opaque boundary of the refinement proof: `fv/Refinement/README.md` states what each function
//! computes.
use crate::params::N;
use blake2::{
    digest::{
        consts::{U32, U64},
        core_api::UpdateCore,
    },
    Blake2b512, Blake2bCore, Blake2s256, Blake2sCore, Digest,
};

/// BLAKE2s-256 and BLAKE2b-512 states that have compressed the public seed padded to one block.
pub(crate) struct Seeded {
    short: Blake2sCore<U32>,
    long: Blake2bCore<U64>,
}

impl Seeded {
    pub(crate) fn new(pk_seed: &[u8; N]) -> Self {
        // Every tree input continues with a 22-byte address. Only that guarantee
        // lets us compress the full seed block now with BLAKE2's final flag clear.
        let mut padded = [0; 128];
        padded[..N].copy_from_slice(pk_seed);
        let mut short = Blake2sCore::<U32>::default();
        let mut long = Blake2bCore::<U64>::default();
        short.update_blocks(core::slice::from_ref((&padded[..64]).into()));
        long.update_blocks(&[padded.into()]);
        Self { short, long }
    }

    /// BLAKE2s-256 of the seed block followed by `address` and the nodes.
    #[inline(always)]
    pub(crate) fn short<const K: usize>(
        &self,
        address: &[u8; 22],
        nodes: &[[u8; N]; K],
    ) -> [u8; 32] {
        let mut hasher = Blake2s256::from_core(self.short.clone());
        hasher.update(address);
        hasher.update(nodes.as_flattened());
        hasher.finalize().into()
    }

    /// BLAKE2b-512 of the seed block followed by `address` and the nodes.
    pub(crate) fn long(&self, address: &[u8; 22], nodes: &[[u8; N]]) -> [u8; 64] {
        let mut hasher = Blake2b512::from_core(self.long.clone());
        hasher.update(address);
        hasher.update(nodes.as_flattened());
        hasher.finalize().into()
    }
}

/// BLAKE2b-512 of the concatenation of `parts`.
pub(crate) fn blake2b_512(parts: &[&[u8]]) -> [u8; 64] {
    let mut hasher = Blake2b512::new();
    for part in parts {
        hasher.update(part);
    }
    hasher.finalize().into()
}

/// BLAKE2s-256 of the concatenation of `parts`.
pub(crate) fn blake2s_256(parts: &[&[u8]]) -> [u8; 32] {
    let mut hasher = Blake2s256::new();
    for part in parts {
        hasher.update(part);
    }
    hasher.finalize().into()
}

/// A BLAKE2s-256 state that has absorbed a prefix. The signer's counter search hashes one prefix
/// with every counter it tries, so the compressions of the prefix run once.
#[cfg(feature = "sign")]
pub(crate) struct Prefixed(Blake2s256);

#[cfg(feature = "sign")]
impl Prefixed {
    /// The state after the concatenation of `parts`.
    pub(crate) fn new(parts: &[&[u8]]) -> Self {
        let mut hasher = Blake2s256::new();
        for part in parts {
            hasher.update(part);
        }
        Self(hasher)
    }

    /// BLAKE2s-256 of the prefix followed by `suffix`.
    #[inline(always)]
    pub(crate) fn finish(&self, suffix: &[u8]) -> [u8; 32] {
        self.0.clone().chain_update(suffix).finalize().into()
    }
}

/// BLAKE2b-512 with the 20-byte `key`, of `seed` followed by the concatenation of `parts`.
#[cfg(feature = "sign")]
pub(crate) fn keyed_blake2b_512(key: &[u8; N], seed: &[u8; N], parts: &[&[u8]]) -> [u8; 64] {
    let mut mac = crate::backend::KeyedBlake2b::new(key, seed);
    for part in parts {
        mac.update(part);
    }
    let mut tag = [0; 64];
    mac.finalize_into(&mut tag);
    tag
}

/// A BLAKE2b-512 state keyed with a 20-byte key that has absorbed a seed and a prefix. The
/// signer's randomizer search hashes one prefix with every counter it tries. The state is as
/// good as the key and is wiped when it drops.
#[cfg(feature = "sign")]
pub(crate) struct KeyedPrefix(crate::backend::KeyedBlake2b);

#[cfg(feature = "sign")]
impl KeyedPrefix {
    /// The state keyed with `key` after `seed` and the concatenation of `parts`.
    pub(crate) fn new(key: &[u8; N], seed: &[u8; N], parts: &[&[u8]]) -> Self {
        let mut mac = crate::backend::KeyedBlake2b::new(key, seed);
        for part in parts {
            mac.update(part);
        }
        Self(mac)
    }

    /// BLAKE2b-512 with the key, of the seed, the prefix and then `suffix`.
    #[inline(always)]
    pub(crate) fn finish(&self, suffix: &[u8]) -> [u8; 64] {
        let mut attempt = self.0.clone();
        attempt.update(suffix);
        let mut tag = [0; 64];
        attempt.finalize_into(&mut tag);
        tag
    }
}

/// BLAKE2b-512 with the 40-byte `key`, of `label` followed by the concatenation of `parts`,
/// written to `tag`. Panics if `label` is empty. The keyed state is wiped when it drops; the
/// caller wipes `tag`.
#[cfg(feature = "sign")]
pub(crate) fn keyed_blake2b_512_into(
    key: &[u8; 2 * N],
    label: &[u8],
    parts: &[&[u8]],
    tag: &mut [u8; 64],
) {
    let mut mac = crate::backend::KeyedBlake2b::new(key, label);
    for part in parts {
        mac.update(part);
    }
    mac.finalize_into(tag);
}

/// Overwrites `secret` with zero bytes, with writes that the compiler keeps.
#[cfg(feature = "sign")]
pub(crate) fn wipe<const L: usize>(secret: &mut [u8; L]) {
    zeroize::Zeroize::zeroize(secret);
}
