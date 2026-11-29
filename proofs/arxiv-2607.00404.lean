import OMAStatements.S_arxiv_2607_00404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_00404.main := by
  intro R _ s hsum hstable
  obtain ⟨u, v, huv⟩ := hsum 1
  have hperm : (∑ x ∈ s, (u : R) * x) = ∑ x ∈ s, x := by
    apply Finset.sum_bij (fun x _ => (u : R) * x)
    · intro x hx; exact hstable u x hx
    · intro x hx y hy hxy; exact u.isUnit.mul_left_cancel hxy
    · intro y hy
      refine ⟨((u⁻¹ : Rˣ) : R) * y, hstable u⁻¹ y hy, ?_⟩
      simp [← mul_assoc]
    · intro x hx; rfl
  have hu : (u : R) * (∑ x ∈ s, x) = ∑ x ∈ s, x := by
    rw [Finset.mul_sum]
    exact hperm
  have hv : (v : R) * (∑ x ∈ s, x) = 0 := by
    have h := congrArg (fun z : R => z * (∑ x ∈ s, x)) huv
    rw [one_mul, add_mul, hu] at h
    have hh : (∑ x ∈ s, x) + (v : R) * (∑ x ∈ s, x) = (∑ x ∈ s, x) + 0 := by simpa using h.symm
    exact add_left_cancel hh
  apply v.isUnit.mul_left_cancel
  simpa using hv