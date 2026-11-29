import OMAStatements.S_arxiv_2611_01029
import Mathlib

open OMA.S_arxiv_2611_01029

private def step (a b : ℤ) (d : ℕ) (hb : (b : ZMod d) * b = 1) :
    Equiv.Perm (ZMod d × ZMod d) where
  toFun x := (x.2, a * x.2 + b * x.1)
  invFun x := (b * (x.2 - a * x.1), x.1)
  left_inv x := by
    apply Prod.ext
    · dsimp
      rw [add_sub_cancel_left, ← mul_assoc, hb, one_mul]
    · rfl
  right_inv x := by
    apply Prod.ext
    · rfl
    · dsimp
      rw [← mul_assoc, hb, one_mul, add_sub_cancel]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01029.main := by
  intro a b d hb hd
  let _ : NeZero d := ⟨hd.ne'⟩
  have hbb : (b : ZMod d) * b = 1 := by rcases hb with rfl | rfl <;> simp
  let e := step a b d hbb
  let v : ℕ → ZMod d × ZMod d := fun n => (term a b n, term a b (n + 1))
  have hv : ∀ n, (e ^ n) (v 0) = v n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      apply Prod.ext
      · rfl
      · change (a : ZMod d) * term a b (n + 1) + (b : ZMod d) * term a b n =
          (term a b (n + 2) : ZMod d)
        simp only [term, Int.cast_add, Int.cast_mul]
  let m := orderOf e
  have hm : 0 < m := (isOfFinOrder_of_finite e).orderOf_pos
  have hperiod (n : ℕ) : (term a b (n + m) : ZMod d) = term a b n := by
    have h : v (n + m) = v n := by
      rw [← hv (n+m), ← hv n, pow_add, show e ^ m = 1 from pow_orderOf_eq_one e, mul_one]
    exact congrArg Prod.fst h
  refine ⟨⟨m, hm, hperiod⟩, ?_⟩
  have hdiv : (d : ℤ) ∣ term a b m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [term] using hperiod 0
  have hex : ∃ k : ℕ, 0 < k ∧ (d : ℤ) ∣ term a b k := ⟨m, hm, hdiv⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hdk => Nat.find_min' hex ⟨hk,hdk⟩⟩