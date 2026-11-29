import OMAStatements.S_arxiv_2611_23767
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_23767

private noncomputable def pairEquiv {F : Type} [Field F] {r : F}
    (hr : r ≠ 0) (htwo : (2 : F) ≠ 0) :
    solutionPairs r ≃ {u : F // u ≠ 0} where
  toFun p := ⟨p.val.1 - p.val.2, by
    intro h
    have h' := p.property
    have he : p.val.1 = p.val.2 := sub_eq_zero.mp h
    rw [he] at h'
    apply hr
    linear_combination h'⟩
  invFun u := ⟨((u.val + r / u.val) / 2, (r / u.val - u.val) / 2), by
    dsimp
    field_simp [u.property, htwo]
    ring⟩
  left_inv p := by
    have hf : (p.val.1 - p.val.2) * (p.val.1 + p.val.2) = r := by
      linear_combination -p.property
    have hn : p.val.1 - p.val.2 ≠ 0 := by
      intro h
      apply hr
      rw [← hf, h, zero_mul]
    have hdiv : r / (p.val.1 - p.val.2) = p.val.1 + p.val.2 := by
      apply (div_eq_iff hn).mpr
      simpa only [mul_comm] using hf.symm
    apply Subtype.ext
    change (((p.val.1 - p.val.2) + r / (p.val.1 - p.val.2)) / 2,
      (r / (p.val.1 - p.val.2) - (p.val.1 - p.val.2)) / 2) = p.val
    rw [hdiv]
    apply Prod.ext <;> dsimp <;> field_simp [htwo] <;> ring
  right_inv u := by
    apply Subtype.ext
    change (u.val + r / u.val) / 2 - (r / u.val - u.val) / 2 = u.val
    field_simp [htwo, u.property]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23767.main := by
  classical
  intro F _ _ _ hchar r hr
  have htwo : (2 : F) ≠ 0 := by
    intro h
    apply Ring.neg_one_ne_one_of_char_ne_two hchar
    linear_combination -h
  let : Fintype (solutionPairs r) := by
    unfold solutionPairs
    infer_instance
  have hcard := Fintype.card_congr (pairEquiv hr htwo)
  have hnonzero : Fintype.card {u : F // u ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun u : F => u = 0)]
    simp
  have hsum : Fintype.card (solutionPairs r) = ∑ s : F, Fintype.card {t : F // t ^ 2 = s ^ 2 - r} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun s t : F => t ^ 2 = s ^ 2 - r))
  rw [hsum, hnonzero] at hcard
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hi := congrArg (fun n : ℕ => (n : ℤ)) hcard
  push_cast [hq] at hi
  have hχ (s : F) : (Fintype.card {t : F // t ^ 2 = s ^ 2 - r} : ℤ) =
      quadraticChar F (s ^ 2 - r) + 1 := by
    have he : Fintype.card {t : F // t ^ 2 = s ^ 2 - r} =
        ({t : F | t ^ 2 = s ^ 2 - r} : Set F).toFinset.card :=
      Fintype.card_of_subtype _ (by simp)
    rw [he]
    exact quadraticChar_card_sqrts hchar (s ^ 2 - r)
  simp only [hχ, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] at hi
  omega