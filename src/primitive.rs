//! The BLAKE2 calls that verification makes. This module is the opaque BLAKE2 boundary of the
//! refinement proof: `fv/Refinement/README.md` states what each function computes.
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
