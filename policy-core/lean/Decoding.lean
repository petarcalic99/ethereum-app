/-
Theorems about decoding (`classify`), stated on the Lean code Aeneas generated from the Rust.
Numbers refer to the properties list in the personal wiki
(`policy-signer-properties/design/function-properties.md`): property 2 (decoding never
crashes) and property 3 (decoding accepts only exact calls).
-/
import Basics
open Aeneas Aeneas.Std Result policy_core

namespace policy_core.proofs

/-- The copy loop of `word_to_addr` never panics and copies bytes 12–31 of the word. -/
theorem word_to_addr_inner_spec (data : Slice Std.U8) (off : Std.Usize) (a : Array Std.U8 20#usize)
    (j : Std.Usize) (hoff : off.val + 32 ≤ data.length) (hj : j.val ≤ 20)
    (ha : ∀ k < j.val, a.val[k]! = data.val[off.val + 12 + k]!) :
    word_to_addr_loop0_loop0 data off a j ⦃ r => ∀ k < 20, r.val[k]! = data.val[off.val + 12 + k]! ⦄ := by
  unfold word_to_addr_loop0_loop0
  apply loop.spec_decr_nat (fun p => 20 - p.2.val)
    (fun p => p.2.val ≤ 20 ∧ ∀ k < p.2.val, p.1.val[k]! = data.val[off.val + 12 + k]!)
  · rintro ⟨a, j⟩ ⟨hj, ha⟩
    dsimp only at hj ha ⊢
    unfold word_to_addr_loop0_loop0.body
    split
    · step*
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      subst_vars
      by_cases hkj : k < j.val
      · have h := ha k hkj
        simp_lists
        simp_lists at h
        exact h
      · have : k = j.val := by scalar_tac
        subst this
        simp_lists
        have : i1.val = off.val + 12 + j.val := by scalar_tac
        simp only [this]
    · simp only [WP.spec_ok]
      intro k hk
      exact ha k (by scalar_tac)
  · exact ⟨hj, ha⟩

/-- `word_to_addr` never panics; an address it returns has 12 zero padding bytes and is bytes 12–31 of the word. -/
theorem word_to_addr_spec (data : Slice Std.U8) (off : Std.Usize)
    (hoff : off.val + 32 ≤ data.length) :
    word_to_addr data off ⦃ o => ∀ r, o = some r →
      (∀ k < 12, data.val[off.val + k]! = 0#u8) ∧
      (∀ k < 20, r.val[k]! = data.val[off.val + 12 + k]!) ⦄ := by
  unfold word_to_addr word_to_addr_loop0
  apply loop.spec_decr_nat (fun i => 12 - i.val)
    (fun i => i.val ≤ 12 ∧ ∀ k < i.val, data.val[off.val + k]! = 0#u8)
  · intro i ⟨hi, hinv⟩
    unfold word_to_addr_loop0.body
    split
    · step*
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      by_cases hki : k < i.val
      · exact hinv k hki
      · have : k = i.val := by scalar_tac
        subst this
        have hne : ¬(i2 != 0#u8) = true := by assumption
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        have hb : off.val + i.val < data.val.length := by simp at hoff ⊢; scalar_tac
        have e : i1.val = off.val + i.val := by scalar_tac
        subst_vars
        simp only [← e]
        have hb' : i1.val < data.val.length := by omega
        simp [List.getElem?_eq_getElem hb', hne]
    · step with word_to_addr_inner_spec data off (Array.repeat 20#usize 0#u8) 0#usize hoff (by simp) (by simp)
      rintro r' ⟨⟩
      exact ⟨fun k hk => hinv k (by scalar_tac), r_post⟩
  · simp

/-- Big-endian value of a list of bytes. -/
def beList (l : List Std.U8) : Nat := l.foldl (fun acc b => acc * 256 + b.val) 0

/-- Big-endian value of bytes `data[s], …, data[s+m-1]`. -/
def be (data : List Std.U8) (s m : Nat) : Nat := beList ((data.drop s).take m)

/-- A big-endian value of `n` bytes is below `256^n` (with an accumulator `a` in front). -/
theorem foldl_be_lt (l : List Std.U8) (a : Nat) :
    l.foldl (fun acc b => acc * 256 + b.val) a < (a + 1) * 256 ^ l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hb : b.val < 256 := by have := b.hBounds; simp at this; scalar_tac
    have := ih (a * 256 + b.val)
    calc _ < (a * 256 + b.val + 1) * 256 ^ l.length := this
      _ ≤ ((a + 1) * 256) * 256 ^ l.length := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * 256 ^ (l.length + 1) := by rw [Nat.pow_succ]; ring

/-- `m` bytes read big-endian give a value below `256^m`. -/
theorem be_lt (data : List Std.U8) (s m : Nat) : be data s m < 256 ^ m := by
  have h := foldl_be_lt ((data.drop s).take m) 0
  simp only [Nat.zero_add, Nat.one_mul] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by simp))

/-- Reading one more byte big-endian shifts the value by a byte and adds that byte. -/
theorem be_succ (data : List Std.U8) (s m : Nat) (h : s + m < data.length) :
    be data s (m + 1) = be data s m * 256 + (data[s + m]'h).val := by
  simp only [be, beList, List.take_add_one, List.foldl_append]
  have : (List.drop s data)[m]? = some (data[s + m]'h) := by simp [List.getElem?_drop]
  rw [this]; simp

/-- The accumulation loop of `word_to_u128` never panics and computes bytes 16–31 of the word big-endian. -/
theorem word_to_u128_inner_value (data : Slice Std.U8) (off : Std.Usize) (v : Std.U128)
    (j : Std.Usize) (hoff : off.val + 32 ≤ data.length) (hj : 16 ≤ j.val ∧ j.val ≤ 32)
    (hv : v.val = be data.val (off.val + 16) (j.val - 16)) :
    word_to_u128_loop0_loop0 data off v j ⦃ r => r.val = be data.val (off.val + 16) 16 ⦄ := by
  unfold word_to_u128_loop0_loop0
  apply loop.spec_decr_nat (fun p => 32 - p.2.val)
    (fun p => 16 ≤ p.2.val ∧ p.2.val ≤ 32 ∧ p.1.val = be data.val (off.val + 16) (p.2.val - 16))
  · rintro ⟨v, j⟩ ⟨hj1, hj2, hv⟩
    dsimp only at hj1 hj2 hv ⊢
    unfold word_to_u128_loop0_loop0.body
    split
    · step*
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hj32 : j.val < 32 := by scalar_tac
      have hb : (off.val + 16) + (j.val - 16) < data.val.length := by
        have : data.length = data.val.length := rfl
        omega
      have hsucc : j1.val - 16 = (j.val - 16) + 1 := by scalar_tac
      rw [hsucc, be_succ _ _ _ hb, v1_post, UScalar.val_or]
      have hlt := be_lt data.val (off.val + 16) (j.val - 16)
      have hsmall : v.val * 256 < U128.size := by
        have h15 : 256 ^ (j.val - 16) ≤ 256 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
        have hsz : (256 : Nat) ^ 15 * 256 = U128.size := by
          simp [U128.size, U128.numBits]
        rw [← hsz]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have hi : i.val = v.val * 2 ^ 8 := by
        rw [i_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa using hsmall)]
      have hi3 : i3.val = i2.val := by subst i3_post; simp
      have hidx : i1.val = off.val + 16 + (j.val - 16) := by scalar_tac
      have hb8 : i3.val < 2 ^ 8 := by rw [hi3]; have := i2.hBounds; simp at this ⊢; scalar_tac
      rw [hi, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb8, Nat.shiftLeft_eq, hi3,
        i2_post, ← hv]
      simp only [hidx]
    · simp only [WP.spec_ok]
      have : j.val = 32 := by scalar_tac
      rw [hv, this]
  · exact ⟨hj.1, hj.2, hv⟩

/-- `word_to_u128` never panics; an amount it returns has 16 zero high bytes and is bytes 16–31 read big-endian. -/
theorem word_to_u128_spec (data : Slice Std.U8) (off : Std.Usize)
    (hoff : off.val + 32 ≤ data.length) :
    word_to_u128 data off ⦃ o => ∀ n, o = some n →
      (∀ k < 16, data.val[off.val + k]! = 0#u8) ∧ n.val = be data.val (off.val + 16) 16 ⦄ := by
  unfold word_to_u128 word_to_u128_loop0
  apply loop.spec_decr_nat (fun i => 16 - i.val)
    (fun i => i.val ≤ 16 ∧ ∀ k < i.val, data.val[off.val + k]! = 0#u8)
  · intro i ⟨hi, hinv⟩
    unfold word_to_u128_loop0.body
    split
    · step*
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      by_cases hki : k < i.val
      · exact hinv k hki
      · have : k = i.val := by scalar_tac
        subst this
        have hne : ¬(i2 != 0#u8) = true := by assumption
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        have e : i1.val = off.val + i.val := by scalar_tac
        subst_vars
        simp only [← e]
        have hb' : i1.val < data.val.length := by simp at hoff; omega
        simp [List.getElem?_eq_getElem hb', hne]
    · step with word_to_u128_inner_value data off 0#u128 16#usize hoff (by simp)
        (by simp [be, beList])
      rintro n' ⟨⟩
      exact ⟨fun k hk => hinv k (by scalar_tac), by assumption⟩
  · simp

/-- `find_fn` never panics on data of 4 bytes or more; a function it returns has exactly the data's first 4 bytes as id. -/
theorem find_fn_spec (data : Slice Std.U8) (hlen : 4 ≤ data.length) :
    find_fn data ⦃ o => ∀ f, o = some f → ∃ row, FUNCTIONS.val[f.val]? = some row ∧
      ∀ k < 4, data.val[k]! = row.selector.val[k]! ⦄ := by
  unfold find_fn find_fn_loop
  apply loop.spec_decr_nat (fun f => 2 - f.val) (fun f => f.val ≤ 2)
  · intro f hf
    unfold find_fn_loop.body
    split
    · have hN : f.val < 2 := by simp [N_FUNCTIONS] at *; scalar_tac
      step*
      rintro f' ⟨⟩
      have hl : f.val < FUNCTIONS.val.length := by simp; scalar_tac
      refine ⟨fr, by rw [fr_post, List.getElem?_eq_getElem hl], fun k hk => ?_⟩
      have hd : 4 ≤ data.val.length := by simpa using hlen
      have hs : fr.selector.val.length = 4 := by simp
      have h0 : k < data.val.length := by omega
      have h1 : k < fr.selector.val.length := by omega
      rw [getElem!_pos data.val k h0, getElem!_pos fr.selector.val k h1]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp_all
    · simp
  · simp

/-- Both rows of `FUNCTIONS` take 2 arguments: the address first, the amount second. -/
theorem functions_row (f : Nat) (h : f < FUNCTIONS.val.length) :
    (FUNCTIONS.val[f]).n_args = 2#usize ∧ (FUNCTIONS.val[f]).dest_arg = 0#usize ∧
    (FUNCTIONS.val[f]).amount_arg = 1#usize := by
  have h2 : f < 2 := by simpa [FUNCTIONS] using h
  rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [FUNCTIONS]

/-- `classify` never panics, and a call it accepts is exactly an id followed by a clean address word and a clean amount word. -/
theorem classify_spec (dest : Option (Array Std.U8 20#usize)) (value : Std.U128)
    (data : Slice Std.U8) :
    classify dest value data ⦃ c => ∀ f t a n, c = Class.Call f t a n →
      dest = some t ∧ value = 0#u128 ∧ data.length = 68 ∧
      (∃ row, FUNCTIONS.val[f.val]? = some row ∧ ∀ k < 4, data.val[k]! = row.selector.val[k]!) ∧
      (∀ k < 12, data.val[4 + k]! = 0#u8) ∧
      (∀ k < 20, a.val[k]! = data.val[16 + k]!) ∧
      (∀ k < 16, data.val[36 + k]! = 0#u8) ∧ n.val = be data.val 52 16 ⦄ := by
  unfold classify
  rcases dest with _ | t
  · simp
  · by_cases h0 : data.len = 0#usize
    · simp [h0]
    by_cases h4 : data.len < 4#usize
    · simp [h0, h4]
    simp only [h0, h4, ite_false]
    step with find_fn_spec data (by scalar_tac)
    split
    · simp
    rename_i f
    by_cases hv : (value != 0#u128) = true
    · simp [hv]
    simp only [hv]
    obtain ⟨row, hrow, hsel⟩ := o_post f rfl
    have hfl : f.val < FUNCTIONS.val.length := by
      rcases (List.getElem?_eq_some_iff.mp hrow) with ⟨h, _⟩; exact h
    obtain ⟨hn, hd, ha⟩ := functions_row f.val hfl
    step*
    subst row_post
    have hne : ¬(data.len != i4) = true := by assumption
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
    have hlen : data.length = 68 := by
      have := congrArg UScalar.val hne; simp [hn] at i3_post this ⊢; omega
    have h6 : i6.val = 4 := by simp [hd] at i5_post; omega
    step with word_to_addr_spec data i6 (by omega)
    split
    · simp
    rename_i a
    step*
    have h8 : i8.val = 36 := by simp [ha] at i7_post; omega
    step with word_to_u128_spec data i8 (by omega)
    split
    · simp
    rename_i n
    simp only [WP.spec_ok]
    rintro f' t' a' n' ⟨⟩
    obtain ⟨hpad, hbytes⟩ := o1_post a rfl
    refine ⟨rfl, by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hv; exact hv, hlen, ⟨_, hrow, hsel⟩, ?_, ?_, ?_⟩
    · simpa [h6] using hpad
    · simpa [h6, Nat.add_assoc] using hbytes
    · obtain ⟨hz, hn⟩ := o2_post n rfl
      exact ⟨by simpa [h8] using hz, by simpa [h8] using hn⟩

/-- Property 2: decoding never crashes, whatever bytes the laptop sends. -/
theorem classify_never_fails (dest : Option (Array Std.U8 20#usize)) (value : Std.U128)
    (data : Slice Std.U8) :
    classify dest value data ⦃ _ => True ⦄ :=
  WP.spec_mono (classify_spec dest value data) (fun _ _ => trivial)

/-- Property 2, equation form: decoding always returns a class. -/
theorem classify_total (dest : Option (Array Std.U8 20#usize)) (value : Std.U128)
    (data : Slice Std.U8) :
    ∃ c, classify dest value data = ok c := by
  obtain ⟨c, hc, -⟩ := spec_iff_ok.mp (classify_never_fails dest value data)
  exact ⟨c, hc⟩

/-- Property 3: an accepted call sends no ETH, is exactly 68 bytes, starts with its function id, has zero padding, and its address and amount are read straight from the bytes. -/
theorem exact_calls_only (dest : Option (Array Std.U8 20#usize)) (value : Std.U128)
    (data : Slice Std.U8) (f : Std.Usize) (t a : Array Std.U8 20#usize) (n : Std.U128)
    (h : classify dest value data = ok (Class.Call f t a n)) :
    dest = some t ∧ value = 0#u128 ∧ data.length = 68 ∧
    (∃ row, FUNCTIONS.val[f.val]? = some row ∧ ∀ k < 4, data.val[k]! = row.selector.val[k]!) ∧
    (∀ k < 12, data.val[4 + k]! = 0#u8) ∧
    (∀ k < 20, a.val[k]! = data.val[16 + k]!) ∧
    (∀ k < 16, data.val[36 + k]! = 0#u8) ∧ n.val = be data.val 52 16 := by
  obtain ⟨c, hc, hp⟩ := spec_iff_ok.mp (classify_spec dest value data)
  rw [h] at hc
  exact hp f t a n (Result.ok_injective hc).symm

/-- Property 3: the two function ids differ, so the same bytes can't be read as two functions. -/
theorem selectors_differ (i j : Nat) (hi : i < FUNCTIONS.val.length) (hj : j < FUNCTIONS.val.length)
    (h : (FUNCTIONS.val[i]).selector = (FUNCTIONS.val[j]).selector) : i = j := by
  have hi2 : i < 2 := by simpa [FUNCTIONS] using hi
  have hj2 : j < 2 := by simpa [FUNCTIONS] using hj
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp only [FUNCTIONS] at h ⊢ <;>
    (have h' := congrArg (fun x => (Std.Array.val x)[0]!.val) h
     simp at h')

end policy_core.proofs
