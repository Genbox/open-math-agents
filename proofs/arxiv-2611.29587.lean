import OMAStatements.S_arxiv_2611_29587
import Mathlib

open OMA.S_arxiv_2611_29587

private lemma vanish (μ : ℝ →₀ ℝ) (h : ∀ p, moment μ p = 0) : μ = 0 := by
  classical
  let S := μ.support
  let e := (Fintype.equivFin S).symm
  let nodes (i : Fin (Fintype.card S)) : ℝ := (e i : ℝ)
  let coeffs (i : Fin (Fintype.card S)) : ℝ := μ (e i)
  have hinj : Function.Injective nodes :=
    fun _ _ he => e.injective (Subtype.ext he)
  have hvec : coeffs = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
    intro k
    calc
      (∑ i, coeffs i * nodes i ^ (k : ℕ)) =
          ∑ x : S, μ x * (x : ℝ) ^ (k : ℕ) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = moment μ k := by
        change (∑ x : S, μ x * (x : ℝ) ^ (k : ℕ)) =
          ∑ x ∈ S, μ x * x ^ (k : ℕ)
        exact Finset.sum_coe_sort S (fun x => μ x * x ^ (k : ℕ))
      _ = 0 := h k
  ext x
  by_cases hx : x ∈ S
  · have he : coeffs (e.symm ⟨x, hx⟩) = 0 := congrFun hvec (e.symm ⟨x,hx⟩)
    simpa [coeffs] using he
  · exact Finsupp.notMem_support_iff.mp hx

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29587.main := by
  constructor
  · intro r d c hdistinct hpos hsum i
    let scaled (j : Fin r) := c j * d j
    have hzero : scaled = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hdistinct
      intro k
      have h := hsum (k.val + 1) (by omega)
      simp only [pow_succ', ← mul_assoc] at h
      exact h
    have hi : c i * d i = 0 := congrFun hzero i
    exact (mul_eq_zero.mp hi).resolve_right (hpos i).ne'
  · intro μ ν hm
    apply sub_eq_zero.mp
    apply vanish
    intro p
    have hh : moment (μ - ν) p = moment μ p - moment ν p := by
      unfold moment
      exact Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)
    rw [hh, hm, sub_self]