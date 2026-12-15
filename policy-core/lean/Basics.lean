/-
Helper facts used by the proofs: a bridge from Aeneas specs to plain equations, and what
the small helper functions of `policy-core` compute (address and token comparison, the
asset lookup, the allowlist lookup). Each one is also a proof that the helper never panics.
-/
import PolicyCore
open Aeneas Aeneas.Std Result policy_core

namespace policy_core.proofs

/-- `m ⦃ v => p v ⦄` (Aeneas's spec notation) holds exactly when `m` returns some value,
without panicking, and that value satisfies `p`. -/
theorem spec_iff_ok {α} {m : Result α} {p : α → Prop} :
    WP.spec m p ↔ ∃ v, m = ok v ∧ p v := by
  constructor
  · intro h
    induction m using Result.cases with
    | ret r => exact ⟨r, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨v, rfl, hv⟩; simpa using hv

/-- `addr_eq` never panics and answers whether the two addresses are equal. -/
theorem addr_eq_spec (a b : Array Std.U8 20#usize) :
    addr_eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold addr_eq addr_eq_loop
  apply loop.spec_decr_nat (fun i => 20 - i.val)
    (fun i => i.val ≤ 20 ∧ ∀ j < i.val, a.val[j]! = b.val[j]!)
  · intro i ⟨hi, hinv⟩
    unfold addr_eq_loop.body
    split
    · step*
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      by_cases hji : j < i.val
      · exact hinv j hji
      · have : j = i.val := by scalar_tac
        subst this
        have ha : i.val < a.val.length := by simp; scalar_tac
        have hb : i.val < b.val.length := by simp; scalar_tac
        have hne : ¬(i1 != i2) = true := by assumption
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        subst_vars
        simp [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, hne]
    · simp only [WP.spec_ok, true_iff]
      apply Std.Array.ext
      apply List.ext_getElem (by simp)
      intro j h1 h2
      have := hinv j (by simp at h1; scalar_tac)
      simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
  · simp

/-- Equation form of `addr_eq_spec`. -/
theorem addr_eq_eq (a b : Array Std.U8 20#usize) : addr_eq a b = ok (Decidable.decide (a = b)) := by
  obtain ⟨r, hr, hp⟩ := spec_iff_ok.mp (addr_eq_spec a b)
  rw [hr]; congr; cases r <;> simp_all

deriving instance Inhabited for policy_core.AssetRule
/-- Only needed to write `FUNCTIONS.val[f]!`; the rows used are always in range. -/
instance : Inhabited FnRow :=
  ⟨{ selector := Array.repeat 4#usize 0#u8, n_args := 0#usize, dest_arg := 0#usize,
     amount_arg := 0#usize, kind := FnKind.Pay }⟩

theorem token_eq_eq (a b : Option (Array Std.U8 20#usize)) :
    token_eq a b = ok (Decidable.decide (a = b)) := by
  unfold token_eq
  cases a <;> cases b <;> simp [addr_eq_eq]

theorem find_asset_spec (cfg : Config) (token : Option (Array Std.U8 20#usize)) :
    find_asset cfg token ⦃ o =>
      (∀ i, o = some i → i.val < cfg.n_assets.val ∧ i.val < 4 ∧
        (cfg.assets.val[i.val]!).token = token) ∧
      (o = none → ∀ j, j < cfg.n_assets.val → j < 4 → (cfg.assets.val[j]!).token ≠ token) ⦄ := by
  unfold find_asset find_asset_loop
  apply loop.spec_decr_nat (fun i => 4 - i.val)
    (fun i => i.val ≤ 4 ∧ ∀ j < i.val, (cfg.assets.val[j]!).token ≠ token)
  · intro i ⟨hi, hinv⟩
    unfold find_asset_loop.body
    simp only [MAX_ASSETS]
    have hlen : cfg.assets.val.length = 4 := by simp
    split
    · split
      · step*
        simp only [token_eq_eq, bind_ok]
        have hb : i.val < cfg.assets.val.length := by scalar_tac
        have hget : cfg.assets.val[i.val]! = ar := by
          rw [ar_post]; simp [List.getElem?_eq_getElem hb]
        split
        · rename_i heq
          simp only [WP.spec_ok, reduceCtorEq, false_implies, and_true]
          intro i' hi'
          cases hi'
          refine ⟨by scalar_tac, by scalar_tac, ?_⟩
          rw [hget]; simpa using heq
        · rename_i hne
          step*
          refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
          by_cases hji : j < i.val
          · exact hinv j hji
          · have : j = i.val := by scalar_tac
            subst this
            rw [hget]; simpa using hne
      · simp only [WP.spec_ok, reduceCtorEq, false_implies, true_and, forall_const]
        intro j _ hj; exact hinv j (by scalar_tac)
    · simp only [WP.spec_ok, reduceCtorEq, false_implies, true_and, forall_const]
      intro j hj _; exact hinv j (by scalar_tac)
  · simp

theorem contains_spec (list : Array (Array Std.U8 20#usize) 8#usize) (n : Std.Usize)
    (a : Array Std.U8 20#usize) :
    contains list n a ⦃ r => r = true ↔ ∃ j, j < n.val ∧ j < 8 ∧ list.val[j]! = a ⦄ := by
  unfold contains contains_loop
  apply loop.spec_decr_nat (fun i => 8 - i.val)
    (fun i => i.val ≤ 8 ∧ ∀ j < i.val, list.val[j]! ≠ a)
  · intro i ⟨hi, hinv⟩
    unfold contains_loop.body
    simp only [MAX_ADDRS]
    have hlen : list.val.length = 8 := by simp
    split
    · split
      · step*
        simp only [addr_eq_eq, bind_ok]
        have hb : i.val < list.val.length := by scalar_tac
        have hget : list.val[i.val]! = a1 := by
          rw [a1_post]; simp [List.getElem?_eq_getElem hb]
        split
        · rename_i heq
          simp only [WP.spec_ok, true_iff]
          exact ⟨i.val, by scalar_tac, by scalar_tac, by rw [hget]; simpa using heq⟩
        · rename_i hne
          step*
          refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
          by_cases hji : j < i.val
          · exact hinv j hji
          · have : j = i.val := by scalar_tac
            subst this
            rw [hget]; simpa using hne
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j _ hj; exact hinv j (by scalar_tac)
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj _; exact hinv j (by scalar_tac)
  · simp

theorem soft_eq (cfg : Config) (r : Reason) :
    soft cfg r = ok (if cfg.button_enabled then Decision.NeedsButton r else Decision.Refuse r) := by
  unfold soft; split <;> simp_all

deriving instance DecidableEq for policy_core.FnKind

theorem fnkind_eq_eq (a b : FnKind) :
    FnKind.Insts.CoreCmpPartialEqFnKind.eq a b = ok (Decidable.decide (a = b)) := by
  cases a <;> cases b <;> simp [FnKind.Insts.CoreCmpPartialEqFnKind.eq, FnKind.read_discriminant]

theorem index_eq {α} [Inhabited α] {n : Std.Usize} (v : Array α n) (i : Std.Usize)
    (h : i.val < n.val) : v.index_usize i = ok (v.val[i.val]!) := by
  have hl : i.val < v.val.length := by simp; exact h
  obtain ⟨x, hx, hp⟩ := spec_iff_ok.mp (Array.index_usize_spec v i hl)
  rw [hx, hp]; simp [List.getElem?_eq_getElem hl]

@[simp] theorem ok_eq_ok {α} {a b : α} : (ok a : Result α) = ok b ↔ a = b :=
  ⟨fun h => Result.ok_injective h, fun h => h ▸ rfl⟩

theorem contains_eq_true {list : Array (Array Std.U8 20#usize) 8#usize} {n : Std.Usize}
    {a : Array Std.U8 20#usize} (h : ∃ j, j < n.val ∧ j < 8 ∧ list.val[j]! = a) :
    contains list n a = ok true := by
  obtain ⟨r, hr, hp⟩ := spec_iff_ok.mp (contains_spec list n a)
  rw [hr, hp.mpr h]

end policy_core.proofs
