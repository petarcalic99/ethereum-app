/-
Theorems about `policy-core`, stated on the Lean code Aeneas generated from the Rust
(`PolicyCore/`). Numbers refer to the properties list in the personal wiki
(`policy-signer-properties/design/function-properties.md`). Decoding (properties 2 and 3)
is in `Decoding.lean`, helper facts in `Basics.lean`.

`f … = ok v` says the Rust code returns `v` without panicking or overflowing, and
`f … ⦃ v => P v ⦄` says it returns some `v` satisfying `P`. A refusal can't be turned into
a signature by a button press.
-/
import Decoding
open Aeneas Aeneas.Std Result policy_core

namespace policy_core.proofs

/-! ## Property 4: charging is exact and can't be gamed -/

private theorem ceil_exact {a d q : Nat} (hd : 0 < d) (hq : q = a / d) (hr : a % d = 0) :
    a ≤ d * q ∧ ∀ k, a ≤ d * k → q ≤ k := by
  have h := Nat.div_add_mod a d
  subst hq
  refine ⟨by rw [hr] at h; omega, fun k hk => ?_⟩
  exact Nat.le_of_mul_le_mul_left (by rw [hr] at h; omega) hd

private theorem ceil_round_up {a d q : Nat} (hd : 0 < d) (hq : q = a / d) (hr : a % d ≠ 0) :
    a ≤ d * (q + 1) ∧ ∀ k, a ≤ d * k → q + 1 ≤ k := by
  have h := Nat.div_add_mod a d
  have hlt := Nat.mod_lt a hd
  subst hq
  refine ⟨by rw [Nat.mul_add]; omega, fun k hk => ?_⟩
  exact Nat.lt_of_mul_lt_mul_left (a := d) (by omega)

/-- `charge` never panics, and when it returns `u` units, `u` is the smallest whole number
of units that covers the amount: `⌈amount / unit⌉`. -/
theorem charge_spec (amount unit : Std.U128) :
    charge amount unit ⦃ o => ∀ u, o = some u →
      0 < unit.val ∧ amount.val ≤ unit.val * u.val ∧
      ∀ k, amount.val ≤ unit.val * k → u.val ≤ k ⦄ := by
  unfold charge
  split
  · simp
  · rename_i hu
    have hu' : 0 < unit.val := by
      rcases Nat.eq_zero_or_pos unit.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hu
      · exact h
    step*
    · intro u hu2
      cases hu2
      have hr : amount.val % unit.val = 0 := by
        have := congrArg UScalar.val ‹i = 0#u128›; simp_all
      have hq : q.val ≤ 4294967295 := by simp_all [U32.rMax]
      have hc : i2.val = q.val := by
        subst i2_post; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
      rw [hc]
      exact ⟨hu', ceil_exact hu' q_post hr⟩
    · intro u hu2
      cases hu2
      have hr : amount.val % unit.val ≠ 0 := by
        intro h; apply ‹¬i = 0#u128›; apply UScalar.eq_of_val_eq; simp_all
      have hv : v.val = q.val + 1 := by simp_all
      have hq : v.val ≤ 4294967295 := by simp_all [U32.rMax]
      have hc : i2.val = v.val := by
        subst i2_post; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
      rw [hc, hv]
      exact ⟨hu', ceil_round_up hu' q_post hr⟩

private theorem charge_some {amount unit : Std.U128} {u : Std.U32}
    (h : charge amount unit = ok (some u)) :
    0 < unit.val ∧ amount.val ≤ unit.val * u.val ∧
      ∀ k, amount.val ≤ unit.val * k → u.val ≤ k := by
  obtain ⟨v, hv, hp⟩ := spec_iff_ok.mp (charge_spec amount unit)
  rw [h] at hv
  exact hp u (Result.ok_injective hv).symm

/-- The units charged cover the full amount, with less than one unit extra. -/
theorem charge_covers_amount {amount unit : Std.U128} {u : Std.U32}
    (h : charge amount unit = ok (some u)) :
    amount.val ≤ u.val * unit.val ∧ u.val * unit.val < amount.val + unit.val := by
  obtain ⟨hd, hcov, hmin⟩ := charge_some h
  refine ⟨by rw [Nat.mul_comm]; exact hcov, ?_⟩
  rw [Nat.mul_comm]
  by_contra hc
  have hu : 1 ≤ u.val := by
    rcases Nat.eq_zero_or_pos u.val with h0 | h0
    · rw [h0] at hc; omega
    · exact h0
  have := hmin (u.val - 1) (by rw [Nat.mul_sub_one]; omega)
  omega

/-- A bigger amount never costs fewer units. -/
theorem charge_monotone {a b unit : Std.U128} {ua ub : Std.U32} (hab : a.val ≤ b.val)
    (ha : charge a unit = ok (some ua)) (hb : charge b unit = ok (some ub)) :
    ua.val ≤ ub.val :=
  (charge_some ha).2.2 ub.val (Nat.le_trans hab (charge_some hb).2.1)

/-- Splitting a payment in two never costs fewer units than paying it at once. -/
theorem charge_split {a b c unit : Std.U128} {ua ub uc : Std.U32}
    (habc : c.val = a.val + b.val) (ha : charge a unit = ok (some ua))
    (hb : charge b unit = ok (some ub)) (hc : charge c unit = ok (some uc)) :
    uc.val ≤ ua.val + ub.val := by
  apply (charge_some hc).2.2
  rw [habc, Nat.mul_add]
  exact Nat.add_le_add (charge_some ha).2.1 (charge_some hb).2.1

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

/-! ## Properties 7–12 on `payment`

`payment` is where every signature and every button request comes from (`decide_only_pays`
below). These theorems describe it directly; the `decide` versions follow. -/

/-- The reasons a press may override. -/
def softReason : Reason → Bool
  | Reason.RecipientNotAllowed | Reason.AboveTxCap | Reason.BudgetExhausted
  | Reason.FeeTooHigh | Reason.ToWhitelisted => true
  | _ => false

/-- `dest` is on the allowlist that applies to this kind of call: recipients for a
payment, spenders for an approval. -/
def listed (cfg : Config) (kind : FnKind) (dest : Array Std.U8 20#usize) : Prop :=
  match kind with
  | FnKind.Pay => ∃ j < cfg.n_recipients.val, j < 8 ∧ cfg.recipients.val[j]! = dest
  | FnKind.Grant => ∃ j < cfg.n_spenders.val, j < 8 ∧ cfg.spenders.val[j]! = dest

/-- Every rule an automatic signature needs: the asset has a rule (`a`), the fee is
within its cap, the amount is within the button ceiling, and either the call revokes an
approval (charged nothing) or the destination is allowlisted, the amount is within the
per-transaction cap, `u` is the charge, and the budget still covers it. -/
def autoSign (cfg : Config) (spent : Spent) (token : Option (Array Std.U8 20#usize))
    (dest : Array Std.U8 20#usize) (amount : Std.U128) (kind : FnKind) (fee_ok : Bool)
    (a : Std.Usize) (u : Std.U32) : Prop :=
  find_asset cfg token = ok (some a) ∧ fee_ok = true ∧
  amount.val ≤ (cfg.assets.val[a.val]!).button_cap.val ∧
  ((kind = FnKind.Grant ∧ amount.val = 0 ∧ u.val = 0) ∨
   (listed cfg kind dest ∧ amount.val ≤ (cfg.assets.val[a.val]!).per_tx_cap.val ∧
    charge amount (cfg.assets.val[a.val]!).unit = ok (some u) ∧
    (spent.units.val[a.val]!).val + u.val ≤ (cfg.assets.val[a.val]!).budget_units.val))

set_option hygiene false in
/-- Unfold `payment` down to plain `if`s: every helper call is replaced by its value.
Uses the names `cfg token dest amount kind spent` of the theorem it runs in. -/
macro "payment_norm" : tactic => `(tactic| (
  unfold payment
  obtain ⟨o, ho, hsome, hnone⟩ := spec_iff_ok.mp (find_asset_spec cfg token)
  obtain ⟨rP, hrP, hPspec⟩ := spec_iff_ok.mp (contains_spec cfg.recipients cfg.n_recipients dest)
  obtain ⟨rG, hrG, hGspec⟩ := spec_iff_ok.mp (contains_spec cfg.spenders cfg.n_spenders dest)
  simp only [ho, soft_eq, fnkind_eq_eq, addr_eq_eq, lift, bind_ok]
  rcases o with _ | a
  · simp_all [autoSign]
  obtain ⟨ha_n, ha4, ha_tok⟩ := hsome a rfl
  clear hsome hnone
  obtain ⟨co, hco, hcspec⟩ := spec_iff_ok.mp (charge_spec amount (cfg.assets.val[a.val]!).unit)
  have hidx : a.val < (4#usize).val := by simpa using ha4
  simp only [index_eq cfg.assets a hidx, index_eq spent.units a hidx, bind_ok]
  cases kind <;> simp only [hrP, hrG, hco, bind_ok, decide_true, reduceCtorEq, decide_false,
    Bool.false_eq_true, ite_true, ite_false] <;>
  rcases co with _ | u <;>
  (try (
    have hb := U32.checked_add_bv_spec (spent.units.val[a.val]!) u
    rcases hck : (spent.units.val[a.val]!).checked_add u with _ | t <;> simp only [hck] at hb ⊢)) <;>
  cases w <;> simp only [bind_ok]))

/-- `payment` asks for a press only when the button is enabled, and only for a soft rule. -/
theorem payment_button_only_soft (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee_ok : Bool) :
    payment cfg w spent token dest amount kind fee_ok ⦃ d =>
      ∀ r, d = Decision.NeedsButton r → cfg.button_enabled = true ∧ softReason r = true ⦄ := by
  payment_norm
  all_goals
    clear hPspec hGspec hcspec hco hrP hrG ho ha_tok ha_n
    (repeat' split) <;> simp_all [softReason]

/-- `payment` signs only when `autoSign` holds. -/
theorem payment_sign_sound (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee_ok : Bool) :
    payment cfg w spent token dest amount kind fee_ok ⦃ d =>
      ∀ a u, d = Decision.Sign a u → autoSign cfg spent token dest amount kind fee_ok a u ⦄ := by
  payment_norm
  all_goals (repeat' split)
  all_goals (simp only [WP.spec_ok]; intro a' u' h; cases h)
  all_goals
    clear hcspec hrP hrG
    simp only [autoSign, listed, ho, true_and]
    simp_all

/-- When `autoSign` holds, `payment` signs. -/
theorem payment_sign_complete (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee_ok : Bool) (a : Std.Usize) (u : Std.U32)
    (h : autoSign cfg spent token dest amount kind fee_ok a u) :
    payment cfg w spent token dest amount kind fee_ok = ok (Decision.Sign a u) := by
  obtain ⟨hfa, hfee, hcap, hrest⟩ := h
  obtain ⟨-, ha4, -⟩ := (spec_iff_ok.mp (find_asset_spec cfg token)).elim
    (fun o ⟨ho, hs, _⟩ => by rw [hfa, ok_eq_ok] at ho; subst ho; exact hs a rfl)
  have hidx : a.val < (4#usize).val := by simpa using ha4
  have hnc : ¬ amount > (cfg.assets.val[a.val]!).button_cap := by scalar_tac
  unfold payment
  simp only [hfa, bind_ok, index_eq cfg.assets a hidx, index_eq spent.units a hidx, hnc,
    ite_false, soft_eq, fnkind_eq_eq, lift, hfee, ite_true]
  rcases hrest with ⟨rfl, h0, hu0⟩ | ⟨hl, htx, hch, hbud⟩
  · have ha0 : amount = 0#u128 := UScalar.eq_of_val_eq (by simpa using h0)
    have hu0' : u = 0#u32 := UScalar.eq_of_val_eq (by simpa using hu0)
    simp [ha0, hu0']
  · have hntx : ¬ amount > (cfg.assets.val[a.val]!).per_tx_cap := by scalar_tac
    have hb := U32.checked_add_bv_spec (spent.units.val[a.val]!) u
    rcases hck : (spent.units.val[a.val]!).checked_add u with _ | t
    · rw [hck] at hb; scalar_tac
    · rw [hck] at hb
      have hnb : ¬ t > (cfg.assets.val[a.val]!).budget_units := by scalar_tac
      cases kind <;> simp only [listed] at hl
      · simp only [decide_false, reduceCtorEq, Bool.false_eq_true, ite_false,
          contains_eq_true hl, bind_ok, hntx, hch, hck, hnb, ite_true]
      · simp only [decide_true, ite_true]
        by_cases ha0 : amount = 0#u128
        · have hu0 : u.val = 0 := by
            have := (charge_some hch).2.2 0 (by simp [ha0])
            omega
          simp [ha0, UScalar.eq_of_val_eq (by simpa using hu0 : u.val = (0#u32).val)]
        · simp only [ha0, ite_false, contains_eq_true hl, bind_ok, hntx, hch, hck, hnb,
            ite_true]

/-- Equation form of `payment_sign_sound`. -/
theorem payment_sign_sound_eq {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent : Spent} {token : Option (Array Std.U8 20#usize)} {dest : Array Std.U8 20#usize}
    {amount : Std.U128} {kind : FnKind} {fee_ok : Bool} {a : Std.Usize} {u : Std.U32}
    (h : payment cfg w spent token dest amount kind fee_ok = ok (Decision.Sign a u)) :
    autoSign cfg spent token dest amount kind fee_ok a u := by
  obtain ⟨d, hd, hp⟩ := spec_iff_ok.mp (payment_sign_sound cfg w spent token dest amount kind fee_ok)
  rw [h, ok_eq_ok] at hd
  exact hp a u hd.symm

/-- A signature after spending more is also a signature after spending less. -/
theorem payment_more_spent (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent spent' : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee_ok : Bool) (a : Std.Usize) (u : Std.U32)
    (hle : ∀ i < 4, (spent.units.val[i]!).val ≤ (spent'.units.val[i]!).val)
    (h : payment cfg w spent' token dest amount kind fee_ok = ok (Decision.Sign a u)) :
    payment cfg w spent token dest amount kind fee_ok = ok (Decision.Sign a u) := by
  obtain ⟨hfa, hfee, hcap, hrest⟩ := payment_sign_sound_eq h
  obtain ⟨-, ha4, -⟩ := (spec_iff_ok.mp (find_asset_spec cfg token)).elim
    (fun o ⟨ho, hs, _⟩ => by rw [hfa, ok_eq_ok] at ho; subst ho; exact hs a rfl)
  apply payment_sign_complete
  refine ⟨hfa, hfee, hcap, ?_⟩
  rcases hrest with h1 | ⟨hl, htx, hch, hbud⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hl, htx, hch, by have := hle a.val ha4; omega⟩

/-- The exact answer of `payment` above the asset's button ceiling. -/
theorem payment_above_ceiling (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee_ok : Bool) (a : Std.Usize)
    (hfa : find_asset cfg token = ok (some a))
    (hcap : (cfg.assets.val[a.val]!).button_cap.val < amount.val) :
    payment cfg w spent token dest amount kind fee_ok =
      ok (if kind = FnKind.Pay ∧ w = some dest then
            (if fee_ok then
              (if cfg.button_enabled then Decision.NeedsButton Reason.ToWhitelisted
               else Decision.Refuse Reason.ToWhitelisted)
             else Decision.Refuse Reason.FeeTooHigh)
          else Decision.Refuse Reason.AboveButtonCap) := by
  obtain ⟨-, ha4, -⟩ := (spec_iff_ok.mp (find_asset_spec cfg token)).elim
    (fun o ⟨ho, hs, _⟩ => by rw [hfa, ok_eq_ok] at ho; subst ho; exact hs a rfl)
  have hidx : a.val < (4#usize).val := by simpa using ha4
  have hc : amount > (cfg.assets.val[a.val]!).button_cap := by scalar_tac
  unfold payment
  simp only [hfa, bind_ok, index_eq cfg.assets a hidx, hc, ite_true, soft_eq, fnkind_eq_eq,
    addr_eq_eq]
  cases w <;> cases kind <;> cases fee_ok <;> simp <;> split <;> simp_all

/-! ## From `decide` to `payment` -/

/-- The payment a decoded transaction asks for, if it is one: token (`none` for ETH),
destination, amount and kind. -/
def asPayment : Class → Option (Option (Array Std.U8 20#usize) × Array Std.U8 20#usize × Std.U128 × FnKind)
  | Class.Eth recv amount => some (none, recv, amount, FnKind.Pay)
  | Class.Call f t recv amount => some (some t, recv, amount, (FUNCTIONS.val[f.val]!).kind)
  | _ => none

/-- For a transaction on the right chain with a fee that fits in 128 bits, `decide` returns
whatever `payment` returns for the payment the data decodes to, with `fee_ok` meaning
`gas_limit · max_fee_per_gas ≤ cfg.max_fee`. -/
theorem decide_pays (cfg : Config) (w : Option (Array Std.U8 20#usize)) (spent : Spent)
    (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize)) (value : Std.U128)
    (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8) (c : Class)
    (token : Option (Array Std.U8 20#usize)) (recv : Array Std.U8 20#usize) (amount : Std.U128)
    (kind : FnKind)
    (hchain : chain_id = cfg.chain_id) (hfit : gas_limit.val * max_fee.val ≤ U128.max)
    (hc : classify dest value data = ok c) (hp : asPayment c = some (token, recv, amount, kind)) :
    decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data =
      payment cfg w spent token recv amount kind
        (Decidable.decide (gas_limit.val * max_fee.val ≤ cfg.max_fee.val)) := by
  subst hchain
  simp only [decide, decide_tx, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
  have hm := U128.checked_mul_bv_spec (UScalar.cast .U128 gas_limit) max_fee
  rcases hmul : U128.checked_mul (UScalar.cast .U128 gas_limit) max_fee with _ | z
  · rw [hmul] at hm; simp at hm; omega
  rw [hmul] at hm
  simp only [U64.cast_U128_val_eq] at hm
  have hle : (z ≤ cfg.max_fee) = (gas_limit.val * max_fee.val ≤ cfg.max_fee.val) := by
    apply propext; constructor <;> intro h <;> scalar_tac
  simp only [lift, bind_ok, hmul, hc]
  cases c <;> simp only [asPayment, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    simp [hle]
  · rename_i f t r n
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    obtain ⟨-, -, -, ⟨row, hrow, -⟩, -⟩ := exact_calls_only dest value data f t r n hc
    have hf : f.val < (2#usize).val := by
      have := (List.getElem?_eq_some_iff.mp hrow).1; simpa [FUNCTIONS] using this
    simp [index_eq FUNCTIONS f hf, hle]

/-- Every decision other than a refusal comes from `payment`: the config is current, the
request is a transaction on the right chain, its fee fits in 128 bits, and its data decodes
to a payment. -/
theorem decide_only_pays {cfg : Config} {w : Option (Array Std.U8 20#usize)} {spent : Spent}
    {epoch_ok : Bool} {req : Request} {data : Slice Std.U8} {d : Decision}
    (h : decide cfg w spent epoch_ok req data = ok d) (hd : ∀ r, d ≠ Decision.Refuse r) :
    epoch_ok = true ∧ ∃ chain_id dest value gas_limit max_fee c token recv amount kind,
      req = Request.Tx chain_id dest value gas_limit max_fee ∧ chain_id = cfg.chain_id ∧
      gas_limit.val * max_fee.val ≤ U128.max ∧ classify dest value data = ok c ∧
      asPayment c = some (token, recv, amount, kind) ∧
      payment cfg w spent token recv amount kind
        (Decidable.decide (gas_limit.val * max_fee.val ≤ cfg.max_fee.val)) = ok d := by
  cases epoch_ok
  · rw [outdated_config_locks, ok_eq_ok] at h; exact absurd h.symm (hd _)
  refine ⟨rfl, ?_⟩
  obtain ⟨hM, hE, hP, hO⟩ := non_payment_requests_refused cfg w spent true data
  cases req with
  | Message => rw [hM, ok_eq_ok] at h; exact absurd h.symm (hd _)
  | Eip7702 => rw [hE, ok_eq_ok] at h; exact absurd h.symm (hd _)
  | PreEip155 => rw [hP, ok_eq_ok] at h; exact absurd h.symm (hd _)
  | Oversized => rw [hO, ok_eq_ok] at h; exact absurd h.symm (hd _)
  | Tx chain_id dest value gas_limit max_fee =>
    by_cases hchain : chain_id = cfg.chain_id
    swap
    · rw [other_chain_refused cfg w spent chain_id dest value gas_limit max_fee data hchain,
        ok_eq_ok] at h
      exact absurd h.symm (hd _)
    subst hchain
    by_cases hfit : gas_limit.val * max_fee.val ≤ U128.max
    swap
    · rw [fee_overflow_refused cfg w spent dest value gas_limit max_fee data (by omega),
        ok_eq_ok] at h
      exact absurd h.symm (hd _)
    obtain ⟨c, hc⟩ := classify_total dest value data
    rcases hp : asPayment c with _ | ⟨token, recv, amount, kind⟩
    · obtain ⟨r, hr⟩ := rejected_calls_refused cfg w spent cfg.chain_id dest value gas_limit
        max_fee data c hc (by cases c <;> simp_all [asPayment, rejected])
      rw [hr, ok_eq_ok] at h; exact absurd h.symm (hd _)
    · refine ⟨_, dest, value, gas_limit, max_fee, c, token, recv, amount, kind, rfl, rfl, hfit,
        hc, hp, ?_⟩
      rw [← decide_pays cfg w spent cfg.chain_id dest value gas_limit max_fee data c token recv
        amount kind rfl hfit hc hp]
      exact h

/-! ## Property 7: an automatic signature means every rule held -/

/-- A signature without a press happens only when every rule holds: the config is current,
the transaction is on the right chain, its fee is within the fee cap, and the payment it
decodes to passes `autoSign` (asset known, under the ceiling, allowlisted or a revoke,
under the per-transaction cap, charged exactly, within the budget). -/
theorem auto_sign_all_rules {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent : Spent} {epoch_ok : Bool} {req : Request} {data : Slice Std.U8}
    {a : Std.Usize} {u : Std.U32}
    (h : decide cfg w spent epoch_ok req data = ok (Decision.Sign a u)) :
    epoch_ok = true ∧ ∃ chain_id dest value gas_limit max_fee c token recv amount kind,
      req = Request.Tx chain_id dest value gas_limit max_fee ∧ chain_id = cfg.chain_id ∧
      classify dest value data = ok c ∧ asPayment c = some (token, recv, amount, kind) ∧
      gas_limit.val * max_fee.val ≤ cfg.max_fee.val ∧
      autoSign cfg spent token recv amount kind true a u := by
  obtain ⟨he, chain_id, dest, value, gas_limit, max_fee, c, token, recv, amount, kind,
    hreq, hchain, -, hc, hp, hpay⟩ := decide_only_pays h (by simp)
  obtain ⟨hfa, hfee, hrest⟩ := payment_sign_sound_eq hpay
  exact ⟨he, chain_id, dest, value, gas_limit, max_fee, c, token, recv, amount, kind, hreq,
    hchain, hc, hp, by simpa using hfee, hfa, rfl, hrest⟩

/-- And the converse: when every rule holds, the payment is signed without a press,
charging exactly `u` units to asset `a`. -/
theorem all_rules_auto_sign (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize))
    (value : Std.U128) (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8)
    (c : Class) (token : Option (Array Std.U8 20#usize)) (recv : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (a : Std.Usize) (u : Std.U32)
    (hchain : chain_id = cfg.chain_id) (hfee : gas_limit.val * max_fee.val ≤ cfg.max_fee.val)
    (hc : classify dest value data = ok c) (hp : asPayment c = some (token, recv, amount, kind))
    (hs : autoSign cfg spent token recv amount kind true a u) :
    decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data
      = ok (Decision.Sign a u) := by
  rw [decide_pays cfg w spent chain_id dest value gas_limit max_fee data c token recv amount
    kind hchain (by have := cfg.max_fee.hBounds; scalar_tac) hc hp]
  obtain ⟨hfa, -, hrest⟩ := hs
  exact payment_sign_complete cfg w spent token recv amount kind _ a u
    ⟨hfa, by simpa using hfee, hrest⟩

/-! ## Property 8: more spending never helps -/

/-- If a request is signed automatically after spending `spent'`, it is also signed, with
the same charge, after spending less (`spent ≤ spent'` for every asset). So having spent
more never turns a refusal or a button request into a signature. -/
theorem more_spending_never_helps {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent spent' : Spent} {epoch_ok : Bool} {req : Request} {data : Slice Std.U8}
    {a : Std.Usize} {u : Std.U32}
    (hle : ∀ i < 4, (spent.units.val[i]!).val ≤ (spent'.units.val[i]!).val)
    (h : decide cfg w spent' epoch_ok req data = ok (Decision.Sign a u)) :
    decide cfg w spent epoch_ok req data = ok (Decision.Sign a u) := by
  obtain ⟨rfl, chain_id, dest, value, gas_limit, max_fee, c, token, recv, amount, kind,
    rfl, hchain, hfit, hc, hp, hpay⟩ := decide_only_pays h (by simp)
  rw [decide_pays cfg w spent chain_id dest value gas_limit max_fee data c token recv amount
    kind hchain hfit hc hp]
  exact payment_more_spent cfg w spent spent' token recv amount kind _ a u hle hpay

/-! ## Properties 9 and 10: the button ceiling is hard; the whitelisted address is a
narrow exception -/

/-- Above an asset's button ceiling the answer is fixed: a payment (not an approval) to
the whitelisted address waits for a press if the fee is within its cap and is refused
otherwise; anything else is refused. Nothing above the ceiling is ever signed without a
press. -/
theorem above_button_ceiling (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize))
    (value : Std.U128) (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8)
    (c : Class) (token : Option (Array Std.U8 20#usize)) (recv : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (a : Std.Usize)
    (hchain : chain_id = cfg.chain_id) (hfit : gas_limit.val * max_fee.val ≤ U128.max)
    (hc : classify dest value data = ok c) (hp : asPayment c = some (token, recv, amount, kind))
    (hfa : find_asset cfg token = ok (some a))
    (hcap : (cfg.assets.val[a.val]!).button_cap.val < amount.val) :
    decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data =
      ok (if kind = FnKind.Pay ∧ w = some recv then
            (if gas_limit.val * max_fee.val ≤ cfg.max_fee.val then
              (if cfg.button_enabled then Decision.NeedsButton Reason.ToWhitelisted
               else Decision.Refuse Reason.ToWhitelisted)
             else Decision.Refuse Reason.FeeTooHigh)
          else Decision.Refuse Reason.AboveButtonCap) := by
  rw [decide_pays cfg w spent chain_id dest value gas_limit max_fee data c token recv amount
    kind hchain hfit hc hp, payment_above_ceiling cfg w spent token recv amount kind _ a hfa hcap]
  simp only [decide_eq_true_eq]

/-! ## Property 11: revoking an approval is always allowed -/

/-- An approval of zero for a token that has a rule is signed without a press and charged
nothing, whatever the spender, as long as the fee is within its cap. -/
theorem revoke_always_allowed (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize))
    (value : Std.U128) (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8)
    (f : Std.Usize) (t spender : Array Std.U8 20#usize) (a : Std.Usize)
    (hchain : chain_id = cfg.chain_id) (hfee : gas_limit.val * max_fee.val ≤ cfg.max_fee.val)
    (hc : classify dest value data = ok (Class.Call f t spender 0#u128))
    (hk : (FUNCTIONS.val[f.val]!).kind = FnKind.Grant)
    (hfa : find_asset cfg (some t) = ok (some a)) :
    decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data
      = ok (Decision.Sign a 0#u32) :=
  all_rules_auto_sign cfg w spent chain_id dest value gas_limit max_fee data _ (some t) spender
    0#u128 FnKind.Grant a 0#u32 hchain hfee hc (by simp only [asPayment, hk])
    ⟨hfa, rfl, by simp, Or.inl ⟨rfl, by simp, by simp⟩⟩

/-! ## Property 12: the button only covers soft rules -/

/-- A button request only happens when the button is enabled, and only for an unknown
recipient, an amount above the per-transaction cap, a used-up budget, a fee above its cap,
or a payment to the whitelisted address above the ceiling. -/
theorem button_only_soft_rules {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent : Spent} {epoch_ok : Bool} {req : Request} {data : Slice Std.U8} {r : Reason}
    (h : decide cfg w spent epoch_ok req data = ok (Decision.NeedsButton r)) :
    cfg.button_enabled = true ∧ softReason r = true := by
  obtain ⟨_, _, _, _, _, _, _, token, recv, amount, kind, _, _, _, _, _, hpay⟩ :=
    decide_only_pays h (by simp)
  obtain ⟨d, hd, hpost⟩ := spec_iff_ok.mp
    (payment_button_only_soft cfg w spent token recv amount kind _)
  rw [hpay, ok_eq_ok] at hd
  exact hpost r hd.symm

end policy_core.proofs
