//! Collatz stopping-time lower-bound verification and potential discovery library.
//!
//! # Trusted Computing Base
//! Only [`arith`], [`phi`], and [`verifier`] are required to check a certificate:
//! a potential table `.txt` file is verified sound when [`phi::find_anchor`] (or
//! [`phi::verify_anchor`]) finds a valid anchor and [`verifier::verify_certificate`] returns
//! `err.is_none()`.
//!
//! [`search`] contains heuristic coordinate-descent and Monte Carlo potential optimizers used
//! only to *discover* candidate potentials before exporting them; it is not part of the TCB.

pub mod arith;
pub mod phi;
pub mod search;
pub mod verifier;
