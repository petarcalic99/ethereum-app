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

/-! ## Fees and the budget

Every automatic signature charges two things: its amount, rounded up to whole units of its
asset and at least one unit, and its fee `gas_limit · max_fee_per_gas`, rounded up to whole
units of the ETH rule, to the ETH budget. Both must still fit their budgets. -/

/-- `fits` never panics and answers `spent + a + b ≤ budget`, computed without overflow. -/
theorem fits_eq (s a b t : Std.U32) :
    fits s a b t = ok (Decidable.decide (s.val + a.val + b.val ≤ t.val)) := by
  unfold fits
  have h1 := U32.checked_add_bv_spec s a
  have ht := t.hBounds
  rcases hc1 : U32.checked_add s a with _ | x <;> simp only [hc1] at h1 <;>
    simp only [lift, bind_ok]
  · simp; scalar_tac
  · have h2 := U32.checked_add_bv_spec x b
    rcases hc2 : U32.checked_add x b with _ | y <;> simp only [hc2] at h2
    · simp; scalar_tac
    · simp; scalar_tac



/-- The reasons a press may override. -/
def softReason : Reason → Bool
  | Reason.RecipientNotAllowed | Reason.AboveTxCap | Reason.BudgetExhausted
  | Reason.FeeTooHigh | Reason.ToWhitelisted => true
  | _ => false

/-- What an automatic signature charges, and why it may: the fee is within its cap; `u` is
`⌈amount / unit⌉` but at least one; `fa` is the ETH rule and `fu` is `⌈fee / unit⌉` in its
units; and both budgets cover the new spending (an ETH payment puts both charges on the
same budget). -/
def chargeOk (cfg : Config) (spent : Spent) (a : Std.Usize) (amount fee : Std.U128)
    (u : Std.U32) (fa : Std.Usize) (fu : Std.U32) : Prop :=
  fee.val ≤ cfg.max_fee.val ∧
  (∃ c : Std.U32, charge amount (cfg.assets.val[a.val]!).unit = ok (some c) ∧
    u.val = max c.val 1) ∧
  find_asset cfg none = ok (some fa) ∧
  charge fee (cfg.assets.val[fa.val]!).unit = ok (some fu) ∧
  (spent.units.val[a.val]!).val + u.val + (if a = fa then fu.val else 0)
    ≤ (cfg.assets.val[a.val]!).budget_units.val ∧
  (spent.units.val[fa.val]!).val + fu.val + (if a = fa then u.val else 0)
    ≤ (cfg.assets.val[fa.val]!).budget_units.val

/-- `charge_payment` never panics; it signs only when `chargeOk` holds, and asks for a
press only when the button is enabled, for a soft rule. -/
theorem charge_payment_spec (cfg : Config) (spent : Spent) (a : Std.Usize)
    (amount fee : Std.U128) (ha : a.val < 4) :
    charge_payment cfg spent a amount fee ⦃ d =>
      (∀ a' u fa fu, d = Decision.Sign a' u fa fu →
        a' = a ∧ chargeOk cfg spent a amount fee u fa fu) ∧
      (∀ r, d = Decision.NeedsButton r → cfg.button_enabled = true ∧ softReason r = true) ⦄ := by
  have hidx : a.val < (4#usize).val := by simpa using ha
  obtain ⟨co, hco, -⟩ := spec_iff_ok.mp (charge_spec amount (cfg.assets.val[a.val]!).unit)
  obtain ⟨o, ho, hsome, -⟩ := spec_iff_ok.mp (find_asset_spec cfg none)
  unfold charge_payment
  simp only [index_eq cfg.assets a hidx, index_eq spent.units a hidx, hco, ho, soft_eq, bind_ok]
  split
  · split <;> simp_all [softReason]
  rename_i hfee
  rcases co with _ | c
  · simp
  have hu : ∃ u : Std.U32, (if c = 0#u32 then (ok 1#u32 : Result Std.U32) else ok c) = ok u ∧
      u.val = max c.val 1 := by
    split
    · rename_i h0; exact ⟨1#u32, rfl, by simp [h0]⟩
    · rename_i h0
      refine ⟨c, rfl, ?_⟩
      have : c.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
  obtain ⟨u, hu1, hu2⟩ := hu
  simp only [hu1, bind_ok]
  rcases o with _ | e
  · cases hb : cfg.button_enabled <;> simp_all [softReason]
  obtain ⟨-, he4, -⟩ := hsome e rfl
  have heidx : e.val < (4#usize).val := by simpa using he4
  obtain ⟨fo, hfo, -⟩ := spec_iff_ok.mp (charge_spec fee (cfg.assets.val[e.val]!).unit)
  simp only [index_eq cfg.assets e heidx, index_eq spent.units e heidx, hfo, bind_ok]
  rcases fo with _ | fu
  · cases hb : cfg.button_enabled <;> simp_all [softReason]
  have hx : ∀ (x y : Std.U32), (if a = e then (ok x : Result Std.U32) else ok y)
      = ok (if a = e then x else y) := by intro x y; split <;> rfl
  simp only [hx, fits_eq, bind_ok]
  split_ifs <;> simp only [WP.spec_ok]
  all_goals first
    | (refine ⟨?_, by simp⟩
       rintro a' u' fa fu' ⟨⟩
       refine ⟨rfl, by scalar_tac, ⟨c, hco, hu2⟩, ho, hfo, ?_, ?_⟩ <;> split <;> simp_all)
    | simp_all [softReason]

/-- When `chargeOk` holds, `charge_payment` signs. -/
theorem charge_payment_complete (cfg : Config) (spent : Spent) (a : Std.Usize)
    (amount fee : Std.U128) (u : Std.U32) (fa : Std.Usize) (fu : Std.U32) (ha : a.val < 4)
    (h : chargeOk cfg spent a amount fee u fa fu) :
    charge_payment cfg spent a amount fee = ok (Decision.Sign a u fa fu) := by
  obtain ⟨hfee, ⟨c, hc, hu⟩, hfa, hfc, hA, hB⟩ := h
  have hidx : a.val < (4#usize).val := by simpa using ha
  obtain ⟨-, hf4, -⟩ := (spec_iff_ok.mp (find_asset_spec cfg none)).elim
    (fun o ⟨ho, hs, _⟩ => by rw [hfa, ok_eq_ok] at ho; subst ho; exact hs fa rfl)
  have hfidx : fa.val < (4#usize).val := by simpa using hf4
  have hnf : ¬ fee > cfg.max_fee := by scalar_tac
  have hu' : (if c = 0#u32 then (ok 1#u32 : Result Std.U32) else ok c) = ok u := by
    split
    · rename_i h0
      subst h0
      simp only [ok_eq_ok]
      apply UScalar.eq_of_val_eq
      simp_all
    · rename_i h0
      simp only [ok_eq_ok]
      apply UScalar.eq_of_val_eq
      have : c.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
  have hx : ∀ (x y : Std.U32), (if a = fa then (ok x : Result Std.U32) else ok y)
      = ok (if a = fa then x else y) := by intro x y; split <;> rfl
  unfold charge_payment
  simp only [hnf, ite_false, index_eq cfg.assets a hidx, index_eq spent.units a hidx, hc, bind_ok,
    hu', hfa, index_eq cfg.assets fa hfidx, index_eq spent.units fa hfidx, hfc, hx, fits_eq]
  by_cases hae : a = fa
  · subst hae; simp_all
  · simp_all

/-! ## Properties 7–12 on `payment`

`payment` is where every signature and every button request comes from (`decide_only_pays`
below). These theorems describe it directly; the `decide` versions follow. -/

/-- `dest` is on the allowlist that applies to this kind of call: recipients for a
payment, spenders for an approval. -/
def listed (cfg : Config) (kind : FnKind) (dest : Array Std.U8 20#usize) : Prop :=
  match kind with
  | FnKind.Pay => ∃ j < cfg.n_recipients.val, j < 8 ∧ cfg.recipients.val[j]! = dest
  | FnKind.Grant => ∃ j < cfg.n_spenders.val, j < 8 ∧ cfg.spenders.val[j]! = dest

/-- Every rule an automatic signature needs: the asset has a rule (`a`), the amount is
within the button ceiling, the call either revokes an approval or goes to an allowlisted
destination within the per-transaction cap, and `chargeOk`: the fee is within its cap and
the charges `u` on `a` and `fu` on the ETH rule `fa` fit their budgets. -/
def autoSign (cfg : Config) (spent : Spent) (token : Option (Array Std.U8 20#usize))
    (dest : Array Std.U8 20#usize) (amount : Std.U128) (kind : FnKind) (fee : Std.U128)
    (a : Std.Usize) (u : Std.U32) (fa : Std.Usize) (fu : Std.U32) : Prop :=
  find_asset cfg token = ok (some a) ∧
  amount.val ≤ (cfg.assets.val[a.val]!).button_cap.val ∧
  ((kind = FnKind.Grant ∧ amount.val = 0) ∨
   (listed cfg kind dest ∧ amount.val ≤ (cfg.assets.val[a.val]!).per_tx_cap.val)) ∧
  chargeOk cfg spent a amount fee u fa fu

theorem needs_button_post {cfg : Config} {P : Std.Usize → Std.U32 → Std.Usize → Std.U32 → Prop}
    {r : Reason} (hb : cfg.button_enabled = true) (hr : softReason r = true) :
    (ok (Decision.NeedsButton r) : Result Decision) ⦃ d => (∀ a u fa fu,
      d = Decision.Sign a u fa fu → P a u fa fu) ∧
      (∀ r, d = Decision.NeedsButton r → cfg.button_enabled = true ∧ softReason r = true) ⦄ := by
  simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and,
    Decision.NeedsButton.injEq]
  rintro r' rfl; exact ⟨hb, hr⟩

/-- … and for every refusal. -/
theorem refuse_post {cfg : Config} {P : Std.Usize → Std.U32 → Std.Usize → Std.U32 → Prop}
    {r : Reason} :
    (ok (Decision.Refuse r) : Result Decision) ⦃ d => (∀ a u fa fu,
      d = Decision.Sign a u fa fu → P a u fa fu) ∧
      (∀ r, d = Decision.NeedsButton r → cfg.button_enabled = true ∧ softReason r = true) ⦄ := by
  simp

/-- `payment` never panics; it signs only when `autoSign` holds, and asks for a press only
when the button is enabled, for a soft rule. -/
theorem payment_spec (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee : Std.U128) :
    payment cfg w spent token dest amount kind fee ⦃ d =>
      (∀ a u fa fu, d = Decision.Sign a u fa fu →
        autoSign cfg spent token dest amount kind fee a u fa fu) ∧
      (∀ r, d = Decision.NeedsButton r → cfg.button_enabled = true ∧ softReason r = true) ⦄ := by
  obtain ⟨o, ho, hsome, -⟩ := spec_iff_ok.mp (find_asset_spec cfg token)
  unfold payment
  simp only [ho, bind_ok]
  rcases o with _ | a
  · simp
  obtain ⟨-, ha4, -⟩ := hsome a rfl
  have hidx : a.val < (4#usize).val := by simpa using ha4
  obtain ⟨d, hd, hpost⟩ := spec_iff_ok.mp (charge_payment_spec cfg spent a amount fee ha4)
  obtain ⟨rP, hrP, hPspec⟩ := spec_iff_ok.mp (contains_spec cfg.recipients cfg.n_recipients dest)
  obtain ⟨rG, hrG, hGspec⟩ := spec_iff_ok.mp (contains_spec cfg.spenders cfg.n_spenders dest)
  simp only [index_eq cfg.assets a hidx, soft_eq, fnkind_eq_eq, addr_eq_eq, bind_ok, hd, hrP, hrG]
  split
  · cases w <;> cases kind <;> simp only [bind_ok, decide_true, decide_false, ite_true,
      ite_false, reduceCtorEq, Bool.false_eq_true] <;> (repeat' split) <;> simp_all [softReason]
  rename_i hcap
  have hnc : amount.val ≤ (cfg.assets.val[a.val]!).button_cap.val := by scalar_tac
  have key : ((kind = FnKind.Grant ∧ amount.val = 0) ∨
      (listed cfg kind dest ∧ amount.val ≤ (cfg.assets.val[a.val]!).per_tx_cap.val)) →
      (ok d : Result Decision) ⦃ d => (∀ a u fa fu, d = Decision.Sign a u fa fu →
        autoSign cfg spent token dest amount kind fee a u fa fu) ∧
      (∀ r, d = Decision.NeedsButton r → cfg.button_enabled = true ∧ softReason r = true) ⦄ := by
    intro hor
    simp only [WP.spec_ok]
    refine ⟨fun a' u fa fu hs => ?_, hpost.2⟩
    obtain ⟨rfl, hc⟩ := hpost.1 _ _ _ _ hs
    exact ⟨ho, hnc, hor, hc⟩
  cases kind <;> simp only [decide_true, decide_false, ite_true, ite_false, reduceCtorEq,
    bind_ok] at key ⊢ <;> split_ifs with h1 h2
  all_goals first
    | exact needs_button_post ‹_› rfl
    | exact refuse_post
    | (apply key; simp only [listed]; first
        | exact Or.inr ⟨hPspec.mp h1, by scalar_tac⟩
        | exact Or.inr ⟨hGspec.mp h2, by scalar_tac⟩
        | exact Or.inl ⟨trivial, by simp only [decide_eq_true_eq] at h1; simp [h1]⟩)


/-- `payment` asks for a press only when the button is enabled, and only for a soft rule. -/
theorem payment_button_only_soft (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee : Std.U128) :
    payment cfg w spent token dest amount kind fee ⦃ d =>
      ∀ r, d = Decision.NeedsButton r → cfg.button_enabled = true ∧ softReason r = true ⦄ := by
  obtain ⟨d, hd, hp⟩ := spec_iff_ok.mp (payment_spec cfg w spent token dest amount kind fee)
  rw [hd]; simpa using hp.2

/-- Equation form of `payment_spec` for a signature. -/
theorem payment_sign_sound_eq {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent : Spent} {token : Option (Array Std.U8 20#usize)} {dest : Array Std.U8 20#usize}
    {amount : Std.U128} {kind : FnKind} {fee : Std.U128} {a : Std.Usize} {u : Std.U32}
    {fa : Std.Usize} {fu : Std.U32}
    (h : payment cfg w spent token dest amount kind fee = ok (Decision.Sign a u fa fu)) :
    autoSign cfg spent token dest amount kind fee a u fa fu := by
  obtain ⟨d, hd, hp⟩ := spec_iff_ok.mp (payment_spec cfg w spent token dest amount kind fee)
  rw [h, ok_eq_ok] at hd
  exact hp.1 a u fa fu hd.symm

/-- The index `find_asset` returns is in range. -/
theorem find_asset_lt {cfg : Config} {token : Option (Array Std.U8 20#usize)} {a : Std.Usize}
    (h : find_asset cfg token = ok (some a)) :
    a.val < cfg.n_assets.val ∧ a.val < 4 ∧ (cfg.assets.val[a.val]!).token = token :=
  (spec_iff_ok.mp (find_asset_spec cfg token)).elim
    (fun o ⟨ho, hs, _⟩ => by rw [h, ok_eq_ok] at ho; subst ho; exact hs a rfl)

/-- When `autoSign` holds, `payment` signs. -/
theorem payment_sign_complete (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee : Std.U128) (a : Std.Usize) (u : Std.U32)
    (fa : Std.Usize) (fu : Std.U32)
    (h : autoSign cfg spent token dest amount kind fee a u fa fu) :
    payment cfg w spent token dest amount kind fee = ok (Decision.Sign a u fa fu) := by
  obtain ⟨hfa, hcap, hrest, hch⟩ := h
  obtain ⟨-, ha4, -⟩ := find_asset_lt hfa
  have hidx : a.val < (4#usize).val := by simpa using ha4
  have hnc : ¬ amount > (cfg.assets.val[a.val]!).button_cap := by scalar_tac
  have hcp := charge_payment_complete cfg spent a amount fee u fa fu ha4 hch
  unfold payment
  simp only [hfa, bind_ok, index_eq cfg.assets a hidx, hnc, ite_false, fnkind_eq_eq]
  rcases hrest with ⟨rfl, h0⟩ | ⟨hl, htx⟩
  · have ha0 : amount = 0#u128 := UScalar.eq_of_val_eq (by simpa using h0)
    subst ha0
    simp only [decide_true, ite_true, bind_ok, hcp]
  · have hntx : ¬ amount > (cfg.assets.val[a.val]!).per_tx_cap := by scalar_tac
    cases kind <;> simp only [listed] at hl
    · simp only [decide_false, reduceCtorEq, ite_false, bind_ok, Bool.false_eq_true,
        contains_eq_true hl, ite_true, hntx, hcp]
    · by_cases ha0 : amount = 0#u128
      · subst ha0
        simp only [decide_true, ite_true, bind_ok, hcp]
      · simp only [decide_true, ite_true, bind_ok, ha0, decide_false, Bool.false_eq_true,
          ite_false, contains_eq_true hl, hntx, hcp]

/-- A signature after spending more is also a signature after spending less. -/
theorem payment_more_spent (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent spent' : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee : Std.U128) (a : Std.Usize) (u : Std.U32)
    (fa : Std.Usize) (fu : Std.U32)
    (hle : ∀ i < 4, (spent.units.val[i]!).val ≤ (spent'.units.val[i]!).val)
    (h : payment cfg w spent' token dest amount kind fee = ok (Decision.Sign a u fa fu)) :
    payment cfg w spent token dest amount kind fee = ok (Decision.Sign a u fa fu) := by
  obtain ⟨hfa, hcap, hrest, hfee, hc, hfa', hfc, hA, hB⟩ := payment_sign_sound_eq h
  obtain ⟨-, ha4, -⟩ := find_asset_lt hfa
  obtain ⟨-, hf4, -⟩ := find_asset_lt hfa'
  apply payment_sign_complete
  exact ⟨hfa, hcap, hrest, hfee, hc, hfa', hfc,
    by have := hle a.val ha4; omega, by have := hle fa.val hf4; omega⟩

/-- The exact answer of `payment` above the asset's button ceiling. -/
theorem payment_above_ceiling (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (token : Option (Array Std.U8 20#usize)) (dest : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee : Std.U128) (a : Std.Usize)
    (hfa : find_asset cfg token = ok (some a))
    (hcap : (cfg.assets.val[a.val]!).button_cap.val < amount.val) :
    payment cfg w spent token dest amount kind fee =
      ok (if kind = FnKind.Pay ∧ w = some dest then
            (if fee.val ≤ cfg.max_fee.val then
              (if cfg.button_enabled then Decision.NeedsButton Reason.ToWhitelisted
               else Decision.Refuse Reason.ToWhitelisted)
             else Decision.Refuse Reason.FeeTooHigh)
          else Decision.Refuse Reason.AboveButtonCap) := by
  obtain ⟨-, ha4, -⟩ := find_asset_lt hfa
  have hidx : a.val < (4#usize).val := by simpa using ha4
  have hc : amount > (cfg.assets.val[a.val]!).button_cap := by scalar_tac
  have hf : (fee > cfg.max_fee) = ¬ (fee.val ≤ cfg.max_fee.val) := by
    apply propext; constructor <;> intro h <;> scalar_tac
  unfold payment
  simp only [hfa, bind_ok, index_eq cfg.assets a hidx, hc, ite_true, soft_eq, fnkind_eq_eq,
    addr_eq_eq, hf]
  cases w <;> cases kind <;> simp
  split <;> simp_all
  by_cases hf : fee.val ≤ cfg.max_fee.val
  · simp [hf, Nat.not_lt.mpr hf]
  · simp [hf, Nat.lt_of_not_le hf]

/-! ## From `decide` to `payment` -/

/-- The payment a decoded transaction asks for, if it is one: token (`none` for ETH),
destination, amount and kind. -/
def asPayment : Class → Option (Option (Array Std.U8 20#usize) × Array Std.U8 20#usize × Std.U128 × FnKind)
  | Class.Eth recv amount => some (none, recv, amount, FnKind.Pay)
  | Class.Call f t recv amount => some (some t, recv, amount, (FUNCTIONS.val[f.val]!).kind)
  | _ => none

/-- For a transaction on the right chain with a fee that fits in 128 bits, `decide` returns
whatever `payment` returns for the payment the data decodes to, with the fee
`gas_limit · max_fee_per_gas`. -/
theorem decide_pays (cfg : Config) (w : Option (Array Std.U8 20#usize)) (spent : Spent)
    (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize)) (value : Std.U128)
    (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8) (c : Class)
    (token : Option (Array Std.U8 20#usize)) (recv : Array Std.U8 20#usize) (amount : Std.U128)
    (kind : FnKind)
    (hchain : chain_id = cfg.chain_id) (hfit : gas_limit.val * max_fee.val ≤ U128.max)
    (hc : classify dest value data = ok c) (hp : asPayment c = some (token, recv, amount, kind)) :
    ∃ fee : Std.U128, fee.val = gas_limit.val * max_fee.val ∧
      decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data =
        payment cfg w spent token recv amount kind fee := by
  subst hchain
  simp only [decide, decide_tx, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
  have hm := U128.checked_mul_bv_spec (UScalar.cast .U128 gas_limit) max_fee
  rcases hmul : U128.checked_mul (UScalar.cast .U128 gas_limit) max_fee with _ | z
  · rw [hmul] at hm; simp at hm; omega
  rw [hmul] at hm
  simp only [U64.cast_U128_val_eq] at hm
  refine ⟨z, hm.2.1, ?_⟩
  simp only [lift, bind_ok, hmul, hc]
  cases c <;> simp only [asPayment, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    simp
  · rename_i f t r n
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    obtain ⟨-, -, -, ⟨row, hrow, -⟩, -⟩ := exact_calls_only dest value data f t r n hc
    have hf : f.val < (2#usize).val := by
      have := (List.getElem?_eq_some_iff.mp hrow).1; simpa [FUNCTIONS] using this
    simp [index_eq FUNCTIONS f hf]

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
      ∃ fee : Std.U128, fee.val = gas_limit.val * max_fee.val ∧
        payment cfg w spent token recv amount kind fee = ok d := by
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
    · obtain ⟨fee, hfee, hdp⟩ := decide_pays cfg w spent cfg.chain_id dest value gas_limit
        max_fee data c token recv amount kind rfl hfit hc hp
      exact ⟨_, dest, value, gas_limit, max_fee, c, token, recv, amount, kind, rfl, rfl, hfit,
        hc, hp, fee, hfee, hdp ▸ h⟩

/-- `decide` never panics or overflows: it always returns a decision. -/
theorem decide_total (cfg : Config) (w : Option (Array Std.U8 20#usize)) (spent : Spent)
    (epoch_ok : Bool) (req : Request) (data : Slice Std.U8) :
    ∃ d, decide cfg w spent epoch_ok req data = ok d := by
  cases epoch_ok
  · exact ⟨_, outdated_config_locks cfg w spent req data⟩
  obtain ⟨hM, hE, hP, hO⟩ := non_payment_requests_refused cfg w spent true data
  cases req with
  | Message => exact ⟨_, hM⟩
  | Eip7702 => exact ⟨_, hE⟩
  | PreEip155 => exact ⟨_, hP⟩
  | Oversized => exact ⟨_, hO⟩
  | Tx chain_id dest value gas_limit max_fee =>
    by_cases hchain : chain_id = cfg.chain_id
    swap
    · exact ⟨_, other_chain_refused cfg w spent chain_id dest value gas_limit max_fee data hchain⟩
    subst hchain
    by_cases hfit : gas_limit.val * max_fee.val ≤ U128.max
    swap
    · exact ⟨_, fee_overflow_refused cfg w spent dest value gas_limit max_fee data (by omega)⟩
    obtain ⟨c, hc⟩ := classify_total dest value data
    rcases hp : asPayment c with _ | ⟨token, recv, amount, kind⟩
    · obtain ⟨r, hr⟩ := rejected_calls_refused cfg w spent cfg.chain_id dest value gas_limit
        max_fee data c hc (by cases c <;> simp_all [asPayment, rejected])
      exact ⟨_, hr⟩
    · obtain ⟨fee, -, hdp⟩ := decide_pays cfg w spent cfg.chain_id dest value gas_limit
        max_fee data c token recv amount kind rfl hfit hc hp
      obtain ⟨d, hd, -⟩ := spec_iff_ok.mp (payment_spec cfg w spent token recv amount kind fee)
      exact ⟨d, hdp ▸ hd⟩

/-! ## Property 7: an automatic signature means every rule held -/

/-- A signature without a press happens only when every rule holds: the config is current,
the transaction is on the right chain, and the payment it decodes to passes `autoSign`
with the transaction's fee (asset known, under the ceiling, allowlisted or a revoke, under
the per-transaction cap, fee within its cap, value and fee charged, both within budget). -/
theorem auto_sign_all_rules {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent : Spent} {epoch_ok : Bool} {req : Request} {data : Slice Std.U8}
    {a : Std.Usize} {u : Std.U32} {fa : Std.Usize} {fu : Std.U32}
    (h : decide cfg w spent epoch_ok req data = ok (Decision.Sign a u fa fu)) :
    epoch_ok = true ∧ ∃ chain_id dest value gas_limit max_fee c token recv amount kind,
      req = Request.Tx chain_id dest value gas_limit max_fee ∧ chain_id = cfg.chain_id ∧
      classify dest value data = ok c ∧ asPayment c = some (token, recv, amount, kind) ∧
      ∃ fee : Std.U128, fee.val = gas_limit.val * max_fee.val ∧
        autoSign cfg spent token recv amount kind fee a u fa fu := by
  obtain ⟨he, chain_id, dest, value, gas_limit, max_fee, c, token, recv, amount, kind,
    hreq, hchain, -, hc, hp, fee, hfee, hpay⟩ := decide_only_pays h (by simp)
  exact ⟨he, chain_id, dest, value, gas_limit, max_fee, c, token, recv, amount, kind, hreq,
    hchain, hc, hp, fee, hfee, payment_sign_sound_eq hpay⟩

/-- And the converse: when every rule holds, the payment is signed without a press,
charging `u` units to asset `a` and `fu` units to the ETH rule `fa`. -/
theorem all_rules_auto_sign (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize))
    (value : Std.U128) (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8)
    (c : Class) (token : Option (Array Std.U8 20#usize)) (recv : Array Std.U8 20#usize)
    (amount : Std.U128) (kind : FnKind) (fee : Std.U128) (a : Std.Usize) (u : Std.U32)
    (fa : Std.Usize) (fu : Std.U32)
    (hchain : chain_id = cfg.chain_id) (hfee : fee.val = gas_limit.val * max_fee.val)
    (hc : classify dest value data = ok c) (hp : asPayment c = some (token, recv, amount, kind))
    (hs : autoSign cfg spent token recv amount kind fee a u fa fu) :
    decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data
      = ok (Decision.Sign a u fa fu) := by
  obtain ⟨fee', hfee', hdp⟩ := decide_pays cfg w spent chain_id dest value gas_limit max_fee
    data c token recv amount kind hchain (by have := fee.hBounds; scalar_tac) hc hp
  have : fee' = fee := UScalar.eq_of_val_eq (by omega)
  subst this
  rw [hdp]
  exact payment_sign_complete cfg w spent token recv amount kind _ a u fa fu hs

/-- Every automatic signature is paid for from the budgets: it charges at least one unit,
its units cover its amount, its fee is charged to the ETH rule `fa` and the fee units cover
the fee, and both budgets cover the spending after the charge. So between two refills,
everything signed without a press, value and fees, stays within the configured budgets. -/
theorem auto_sign_is_charged {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent : Spent} {epoch_ok : Bool} {req : Request} {data : Slice Std.U8}
    {a : Std.Usize} {u : Std.U32} {fa : Std.Usize} {fu : Std.U32}
    (h : decide cfg w spent epoch_ok req data = ok (Decision.Sign a u fa fu)) :
    ∃ chain_id dest value gas_limit max_fee c token recv amount kind,
      req = Request.Tx chain_id dest value gas_limit max_fee ∧
      classify dest value data = ok c ∧ asPayment c = some (token, recv, amount, kind) ∧
      1 ≤ u.val ∧ amount.val ≤ u.val * (cfg.assets.val[a.val]!).unit.val ∧
      fa.val < cfg.n_assets.val ∧ (cfg.assets.val[fa.val]!).token = none ∧
      gas_limit.val * max_fee.val ≤ fu.val * (cfg.assets.val[fa.val]!).unit.val ∧
      (spent.units.val[a.val]!).val + u.val + (if a = fa then fu.val else 0)
        ≤ (cfg.assets.val[a.val]!).budget_units.val ∧
      (spent.units.val[fa.val]!).val + fu.val + (if a = fa then u.val else 0)
        ≤ (cfg.assets.val[fa.val]!).budget_units.val := by
  obtain ⟨-, chain_id, dest, value, gas_limit, max_fee, c, token, recv, amount, kind, hreq, -,
    hc, hp, fee, hfee, -, -, -, -, ⟨k, hk, hu⟩, hfa, hfc, hA, hB⟩ := auto_sign_all_rules h
  obtain ⟨hn, -, htok⟩ := find_asset_lt hfa
  have hcov := (charge_covers_amount hk).1
  have hfcov := (charge_covers_amount hfc).1
  refine ⟨chain_id, dest, value, gas_limit, max_fee, c, token, recv, amount, kind, hreq, hc, hp,
    by omega, Nat.le_trans hcov (Nat.mul_le_mul_right _ (by omega)), hn, htok,
    by rw [← hfee]; exact hfcov, hA, hB⟩

/-! ## Property 8: more spending never helps -/

/-- If a request is signed automatically after spending `spent'`, it is also signed, with
the same charges, after spending less (`spent ≤ spent'` for every asset). So having spent
more never turns a refusal or a button request into a signature. -/
theorem more_spending_never_helps {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent spent' : Spent} {epoch_ok : Bool} {req : Request} {data : Slice Std.U8}
    {a : Std.Usize} {u : Std.U32} {fa : Std.Usize} {fu : Std.U32}
    (hle : ∀ i < 4, (spent.units.val[i]!).val ≤ (spent'.units.val[i]!).val)
    (h : decide cfg w spent' epoch_ok req data = ok (Decision.Sign a u fa fu)) :
    decide cfg w spent epoch_ok req data = ok (Decision.Sign a u fa fu) := by
  obtain ⟨rfl, chain_id, dest, value, gas_limit, max_fee, c, token, recv, amount, kind,
    rfl, hchain, hfit, hc, hp, fee, hfee, hpay⟩ := decide_only_pays h (by simp)
  obtain ⟨fee', hfee', hdp⟩ := decide_pays cfg w spent chain_id dest value gas_limit max_fee
    data c token recv amount kind hchain hfit hc hp
  have : fee' = fee := UScalar.eq_of_val_eq (by omega)
  subst this
  rw [hdp]
  exact payment_more_spent cfg w spent spent' token recv amount kind _ a u fa fu hle hpay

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
  obtain ⟨fee, hfee, hdp⟩ := decide_pays cfg w spent chain_id dest value gas_limit max_fee
    data c token recv amount kind hchain hfit hc hp
  rw [hdp, payment_above_ceiling cfg w spent token recv amount kind _ a hfa hcap, hfee]

/-! ## Property 11: revoking an approval needs no allowlist -/

/-- An approval of zero for a token that has a rule is signed without a press whatever the
spender, as long as the fee is within its cap and the budgets cover one unit of the token
and the fee: revoking only lowers risk, but it is still charged. -/
theorem revoke_any_spender (cfg : Config) (w : Option (Array Std.U8 20#usize))
    (spent : Spent) (chain_id : Std.U64) (dest : Option (Array Std.U8 20#usize))
    (value : Std.U128) (gas_limit : Std.U64) (max_fee : Std.U128) (data : Slice Std.U8)
    (f : Std.Usize) (t spender : Array Std.U8 20#usize) (fee : Std.U128) (a : Std.Usize)
    (u : Std.U32) (fa : Std.Usize) (fu : Std.U32)
    (hchain : chain_id = cfg.chain_id) (hfee : fee.val = gas_limit.val * max_fee.val)
    (hc : classify dest value data = ok (Class.Call f t spender 0#u128))
    (hk : (FUNCTIONS.val[f.val]!).kind = FnKind.Grant)
    (hfa : find_asset cfg (some t) = ok (some a))
    (hch : chargeOk cfg spent a 0#u128 fee u fa fu) :
    decide cfg w spent true (Request.Tx chain_id dest value gas_limit max_fee) data
      = ok (Decision.Sign a u fa fu) :=
  all_rules_auto_sign cfg w spent chain_id dest value gas_limit max_fee data _ (some t) spender
    0#u128 FnKind.Grant fee a u fa fu hchain hfee hc (by simp only [asPayment, hk])
    ⟨hfa, by simp, Or.inl ⟨rfl, by simp⟩, hch⟩

/-! ## Property 12: the button only covers soft rules -/

/-- A button request only happens when the button is enabled, and only for an unknown
recipient, an amount above the per-transaction cap, a used-up budget, a fee above its cap
or without an ETH budget, or a payment to the whitelisted address above the ceiling. -/
theorem button_only_soft_rules {cfg : Config} {w : Option (Array Std.U8 20#usize)}
    {spent : Spent} {epoch_ok : Bool} {req : Request} {data : Slice Std.U8} {r : Reason}
    (h : decide cfg w spent epoch_ok req data = ok (Decision.NeedsButton r)) :
    cfg.button_enabled = true ∧ softReason r = true := by
  obtain ⟨_, _, _, _, _, _, _, token, recv, amount, kind, _, _, _, _, _, fee, _, hpay⟩ :=
    decide_only_pays h (by simp)
  obtain ⟨d, hd, hpost⟩ := spec_iff_ok.mp
    (payment_button_only_soft cfg w spent token recv amount kind fee)
  rw [hpay, ok_eq_ok] at hd
  exact hpost r hd.symm

end policy_core.proofs
