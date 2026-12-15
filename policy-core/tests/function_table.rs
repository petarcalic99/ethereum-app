//! Property 1: the function table is well formed. Not proven in Lean because the id check
//! needs keccak-256.

use policy_core::{FnKind, FUNCTIONS};
use sha3::{Digest, Keccak256};

const SIGNATURES: [(&str, FnKind); 2] =
    [("transfer(address,uint256)", FnKind::Pay), ("approve(address,uint256)", FnKind::Grant)];

#[test]
fn function_table_is_well_formed() {
    assert_eq!(FUNCTIONS.len(), SIGNATURES.len());
    for (row, (sig, kind)) in FUNCTIONS.iter().zip(SIGNATURES) {
        // The id is the first 4 bytes of keccak-256 of the signature.
        assert_eq!(row.selector[..], Keccak256::digest(sig.as_bytes())[..4], "{sig}");
        assert_eq!(row.kind, kind, "{sig}");
        // Both functions take (address, uint256): recipient first, amount second.
        assert_eq!((row.n_args, row.dest_arg, row.amount_arg), (2, 0, 1), "{sig}");
    }
    assert_ne!(FUNCTIONS[0].selector, FUNCTIONS[1].selector);
}
