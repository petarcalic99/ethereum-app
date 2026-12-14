/-
Theorems about `policy-core`, stated on the Lean code Aeneas generated from the Rust
(`PolicyCore/`). Numbers refer to the properties list in the personal wiki
(`policy-signer-properties/design/function-properties.md`).

`decide … = ok (Decision.Refuse r)` says three things at once: the Rust code returns,
it does not panic or overflow, and the answer is a refusal, so no button press can
turn it into a signature.
-/
import PolicyCore
open Aeneas Aeneas.Std Result policy_core

namespace policy_core.proofs

/-! ## Property 5: an outdated config locks the device -/

/-- If the stored config's version does not match its one-way counter, every request
is refused, whatever it contains. -/
theorem outdated_config_locks (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (req : Request) (data : Slice Std.U8) :
    decide cfg w spent false req data = ok (Decision.Refuse Reason.ConfigLocked) := by
  simp [decide]

/-! ## Property 6: some requests are always refused, even with a press -/

/-- Signed messages (EIP-191, EIP-712), EIP-7702 delegations, transactions without a
chain id and values too large to count are refused. -/
theorem non_payment_requests_refused (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (epoch_ok : Bool) (data : Slice Std.U8) :
    decide cfg w spent epoch_ok Request.Message data
      = ok (Decision.Refuse (if epoch_ok then Reason.Message else Reason.ConfigLocked)) ∧
    decide cfg w spent epoch_ok Request.Eip7702 data
      = ok (Decision.Refuse (if epoch_ok then Reason.Eip7702 else Reason.ConfigLocked)) ∧
    decide cfg w spent epoch_ok Request.PreEip155 data
      = ok (Decision.Refuse (if epoch_ok then Reason.PreEip155 else Reason.ConfigLocked)) ∧
    decide cfg w spent epoch_ok Request.Oversized data
      = ok (Decision.Refuse (if epoch_ok then Reason.Oversized else Reason.ConfigLocked)) := by
  cases epoch_ok <;> simp [decide]

/-- A transaction for another chain is refused. -/
theorem other_chain_refused (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize))
    (value : Std.U128) (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8)
    (h : chain_id ≠ cfg.chain_id) :
    decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data
      = ok (Decision.Refuse Reason.ChainNotAllowed) := by
  simp [decide, decide_tx, h]

/-- A fee too large to count (`gas_limit · max_fee_per_gas` above `u128`) is refused. -/
theorem fee_overflow_refused (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (dest : Option (Array Std.U8 20#usize))
    (value : Std.U128) (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8)
    (h : gas_limit.val * max_fee.val > U128.max) :
    decide cfg w spent true (Request.Tx cfg.chain_id dest value gas_limit max_fee) data
      = ok (Decision.Refuse Reason.Oversized) := by
  simp only [decide, decide_tx, bne_self_eq_false, Bool.false_eq_true, ite_false]
  have hm := U128.checked_mul_bv_spec (UScalar.cast .U128 gas_limit) max_fee
  cases hmul : U128.checked_mul (UScalar.cast .U128 gas_limit) max_fee with
  | none => simp [lift, hmul]
  | some z => rw [hmul] at hm; simp at hm; omega

/-- The calls decoding rejects: contract creation, malformed or unknown calls, ETH sent
along with a token call, and amounts too large to count. -/
def rejected : Class → Bool
  | Class.Creation | Class.Malformed | Class.EthWithCall | Class.Oversized
  | Class.Unknown => true
  | _ => false

/-- Every call that decoding rejects is refused, whatever the chain or the fee. -/
theorem rejected_calls_refused (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize))
    (value : Std.U128) (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8)
    (c : Class) (hc : classify dest value data = ok c) (hr : rejected c) :
    ∃ r, decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data
      = ok (Decision.Refuse r) := by
  simp only [decide, decide_tx, ite_true]
  split
  · exact ⟨_, rfl⟩
  · cases hmul : U128.checked_mul (UScalar.cast .U128 gas_limit) max_fee with
    | none => simp [lift, hmul]
    | some z => cases c <;> simp_all [lift, rejected]

end policy_core.proofs
