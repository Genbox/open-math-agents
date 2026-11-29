import OMAStatements.S_arxiv_2611_31219
import Mathlib

open OMA.S_arxiv_2611_31219

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31219.main := by
  intro n a b ha hb ha0 hb0 hab
  have hex : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨i, hi⟩ := hex
  have ha1 : ∃ j, a j = 1 := by
    by_contra! h
    apply ha0
    funext j
    rcases ha j with hj | hj
    · exact hj
    · exact (h j hj).elim
  have hb1 : ∃ j, b j = 1 := by
    by_contra! h
    apply hb0
    funext j
    rcases hb j with hj | hj
    · exact hj
    · exact (h j hj).elim
  have hminor : ∃ j, (a i * b j - a j * b i)^2 = 1 := by
    rcases ha i with hai | hai <;> rcases hb i with hbi | hbi
    · exact (hi (hai.trans hbi.symm)).elim
    · obtain ⟨j, hj⟩ := ha1
      exact ⟨j, by simp [hai, hbi, hj]⟩
    · obtain ⟨j, hj⟩ := hb1
      exact ⟨j, by simp [hai, hbi, hj]⟩
    · exact (hi (hai.trans hbi.symm)).elim
  obtain ⟨j, hd⟩ := hminor
  have hij : i ≠ j := by
    intro h
    subst j
    rw [sub_self] at hd
    norm_num at hd
  let d := a i * b j - a j * b i
  have hd0 : d ≠ 0 := by
    intro h
    change d ^ 2 = 1 at hd
    simp [h] at hd
  constructor
  · let F : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := {
      toFun := fun x r => x i * a r + x j * b r + if r = i ∨ r = j then 0 else x r
      map_add' := by
        intro x y
        funext r
        by_cases h : r = i ∨ r = j <;> simp [h, add_mul] <;> ring
      map_smul' := by
        intro c x
        funext r
        by_cases h : r = i ∨ r = j <;> simp [h, mul_add] <;> ring }
    have hF (x : Fin n → ℤ) (r : Fin n) :
        F x r = x i * a r + x j * b r + if r = i ∨ r = j then 0 else x r := rfl
    have hbij : Function.Bijective F := by
      constructor
      · intro x y h
        have h₁ := congrFun h i
        have h₂ := congrFun h j
        rw [hF, hF] at h₁ h₂
        simp at h₁ h₂
        have hi' : d * x i = d * y i := by
          dsimp [d]
          linear_combination b j * h₁ - b i * h₂
        have hj' : d * x j = d * y j := by
          dsimp [d]
          linear_combination a i * h₂ - a j * h₁
        have hxi := mul_left_cancel₀ hd0 hi'
        have hxj := mul_left_cancel₀ hd0 hj'
        funext r
        by_cases hri : r = i
        · simpa [hri] using hxi
        by_cases hrj : r = j
        · simpa [hrj] using hxj
        have hr := congrFun h r
        rw [hF, hF] at hr
        simpa [hri, hrj, hxi, hxj] using hr
      · intro y
        let u := d * (b j * y i - b i * y j)
        let v := d * (a i * y j - a j * y i)
        let x : Fin n → ℤ := fun r =>
          if r = i then u else if r = j then v else y r - u * a r - v * b r
        refine ⟨x, ?_⟩
        funext r
        rw [hF]
        have hui : x i = u := by simp [x]
        have hvj : x j = v := by simp [x, hij.symm]
        rw [hui, hvj]
        by_cases hri : r = i
        · subst r
          simp only [true_or, if_true, add_zero]
          dsimp [u, v, d]
          linear_combination y i * hd
        by_cases hrj : r = j
        · subst r
          simp only [or_true, if_true, add_zero]
          dsimp [u, v, d]
          linear_combination y j * hd
        simp [x, hri, hrj]
    let e := LinearEquiv.ofBijective F hbij
    let B := (Pi.basisFun ℤ (Fin n)).map e
    refine ⟨i, j, B, hij, ?_, ?_⟩
    · funext r
      change F (Pi.basisFun ℤ (Fin n) i) r = a r
      rw [hF]
      by_cases hri : r = i <;> by_cases hrj : r = j <;>
        simp [Pi.basisFun_apply, hri, hrj, hij, hij.symm]
    · funext r
      change F (Pi.basisFun ℤ (Fin n) j) r = b r
      rw [hF]
      by_cases hri : r = i <;> by_cases hrj : r = j <;>
        simp [Pi.basisFun_apply, hri, hrj, hij, hij.symm]
  · intro x
    constructor
    · rintro ⟨u, v, huv⟩
      let U := d * (b j * x i - b i * x j)
      let V := d * (a i * x j - a j * x i)
      have hdQ : ((a i : ℚ) * (b j : ℚ) - (a j : ℚ) * (b i : ℚ)) ^ 2 = 1 := by
        exact_mod_cast hd
      have hU : (U : ℚ) = u := by
        dsimp [U, d]
        push_cast
        rw [huv i, huv j]
        linear_combination u * hdQ
      have hV : (V : ℚ) = v := by
        dsimp [V, d]
        push_cast
        rw [huv i, huv j]
        linear_combination v * hdQ
      refine ⟨U, V, fun r => ?_⟩
      have hr := huv r
      rw [← hU, ← hV] at hr
      exact_mod_cast hr
    · rintro ⟨u, v, huv⟩
      exact ⟨(u : ℚ), (v : ℚ), fun r => by exact_mod_cast huv r⟩