//! Bonsai (ZPQ-B2SB-160) is a hash-based post-quantum signature scheme proposed for
//! Zcash transparent outputs. See `docs/spec.md` for the full definition.
//!
//! [`verify`] needs no allocation and no standard library. The `sign` feature adds the
//! reference signer, `SigningKey`. The default `std` feature enables `sign`.
#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]
// Test builds allow unsafe code only in the valgrind client requests of `src/ctgrind.rs`.
#![cfg_attr(test, deny(unsafe_code))]

#[cfg(feature = "sign")]
extern crate alloc;
#[cfg(any(test, feature = "std"))]
extern crate std;

#[cfg(feature = "sign")]
mod backend;
#[cfg(all(test, feature = "sign"))]
mod ctgrind;
mod fors;
mod hash;
#[cfg(test)]
mod log;
pub mod params;
mod primitive;
#[cfg(feature = "sign")]
mod sign;
#[cfg(all(test, feature = "sign"))]
mod tests;
#[cfg(feature = "trace")]
pub mod trace;
#[cfg(not(feature = "trace"))]
mod trace;
#[cfg(any(test, kani))]
mod uniqueness;
mod verify;
mod wots;

pub use params::{PUBLIC_KEY_BYTES, SIGNATURE_BYTES};
#[cfg(feature = "sign")]
pub use sign::{KeyMode, SigningKey};
pub use verify::verify;
