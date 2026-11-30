import OMAStatements.S_mo_171634
import Mathlib

open scoped BigOperators

open Matrix

open OMA.S_mo_171634

lemma conj_chi {n : ℕ} [NeZero n] (x : ZMod n) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h1 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul]; simp
  have h2 := Complex.mul_conj (ZMod.stdAddChar x)
  rw [Complex.normSq_eq_norm_sq, AddChar.norm_apply] at h2
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  apply mul_left_cancel₀ hne
  rw [h1, h2]; simp

lemma weyl_key {n : ℕ} [NeZero n] (a b a' b' : ZMod n) :
    (weyl a b)ᴴ * weyl a' b' = Matrix.of fun k l =>
      if k + a = l + a' then
        ZMod.stdAddChar (-(b * k)) * ZMod.stdAddChar (b' * l) else 0 := by
  ext k l
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (k + a)]
  · by_cases h : k + a = l + a'
    · simp [Matrix.conjTranspose_apply, weyl, h, Complex.star_def, conj_chi]
    · simp [Matrix.conjTranspose_apply, weyl, h]
  · intro i _ hi
    simp [Matrix.conjTranspose_apply, weyl, hi]
  · simp

lemma weyl_unitary {n : ℕ} [NeZero n] (a b : ZMod n) :
    weyl a b ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have := weyl_key a b a b
  rw [Matrix.star_eq_conjTranspose, this]
  ext k l
  by_cases h : k = l
  · subst h; simp [← AddChar.map_add_eq_mul]
  · have : ¬ k + a = l + a := fun e => h (add_right_cancel e)
    simp [this, h]

theorem OMA.solution : type_of% @OMA.S_mo_171634.main := by
  intro n _ U hU
  have hW : ∀ a b : ZMod n, star (U * weyl a b) * (U * weyl a b) = 1 := by
    intro a b
    have h1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
    have h2 := (Matrix.mem_unitaryGroup_iff'.mp (weyl_unitary a b))
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star U), h1, Matrix.one_mul, h2]
  refine ⟨fun p => Matrix.mem_unitaryGroup_iff'.mpr (hW p.1 p.2), ?_⟩
  intro p q
  have e : (U * weyl p.1 p.2)ᴴ * (U * weyl q.1 q.2) = (weyl p.1 p.2)ᴴ * weyl q.1 q.2 := by
    have h1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, 
      show Uᴴ * U = 1 from h1, Matrix.one_mul]
  rw [e, weyl_key, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.of_apply]
  by_cases h : p.1 = q.1
  · simp only [add_left_inj, h, if_true]
    simp_rw [← AddChar.map_add_eq_mul]
    have := fun x : ZMod n => (show -(p.2 * x) + q.2 * x = x * (q.2 - p.2) by ring)
    simp_rw [this]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
    by_cases h2 : q.2 - p.2 = 0
    · have : p = q := Prod.ext h (by have := sub_eq_zero.mp h2; exact this.symm)
      simp [h2, this]
    · have : p ≠ q := fun e => h2 (by rw [e]; simp)
      simp [h2, this]
  · have : p ≠ q := fun e => h (by rw [e])
    simp [h, this]
