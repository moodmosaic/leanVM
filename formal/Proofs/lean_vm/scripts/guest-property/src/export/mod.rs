//! A node's witness, recorded as `aggregate` hands it to the prover. A child of the `aggregation` crate's root (the
//! overlay's appended line, `../guest-export/build.rs`, which names this directory), so `super::` is that crate,
//! private items included.

use super::hints::{FORGE, Hints};
use super::statement::statement_digest;
use super::{AggregateClaims, AggregateProof, OutputClaims, aggregate};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;
use std::cell::RefCell;
use std::rc::Rc;

/// The hint streams of a run: each a name and its entries, in the order the guest pops them.
pub type Witness = Vec<(String, Vec<Vec<F192>>)>;

pub type Node = (AggregateClaims, AggregateProof);

/// `aggregate` with every covered claim as output, at rate 2: the node, the witness its guest ran on and that run's
/// public input. The witness is read through the hook `aggregation`'s tests forge one with, unchanged.
pub fn captured(
    children: &[Node],
    raw_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    raw_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    blobs: Option<&lean_da::BlobMatrix>,
) -> Result<(Node, Witness, [F192; 2]), String> {
    let seen = Rc::new(RefCell::new(Witness::new()));
    let sink = Rc::clone(&seen);
    FORGE.with(|forge| {
        *forge.borrow_mut() = Some(Box::new(move |hints: &mut Hints| *sink.borrow_mut() = hints.0.clone()));
    });
    let (claims, proof, _) =
        aggregate(children, raw_xmss, raw_sphincs, blobs, OutputClaims::All, 2).map_err(|e| format!("{e:?}"))?;
    let public_input = statement_digest(&claims, &proof.defer);
    Ok(((claims, proof), seen.take(), public_input))
}
