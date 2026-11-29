import OMAStatements.S_arxiv_2610_35783

open OMA.S_arxiv_2610_35783
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35783.main := by
  intro n r ρ z hρ hsum hne hz
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => 0 < ρ i)
  let w : Fin n → ℝ := fun i => ρ i / ‖z-r i‖^2
  have hex : ∃ i, 0 < ρ i := by
    by_contra hn
    push_neg at hn
    have hh : (∑ i, ρ i) ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
    linarith
  have hw : ∀ i ∈ s, 0 ≤ w i := by
    intro i hi
    exact div_nonneg (hρ i) (sq_nonneg _)
  have hwp : 0 < ∑ i ∈ s, w i := by
    obtain ⟨i, hi⟩ := hex
    apply Finset.sum_pos' hw
    exact ⟨i, by simp [s, hi], div_pos hi (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne i))))⟩
  have hzfilter : (∑ i ∈ s, (ρ i : ℂ) / (z-r i)) = 0 := by
    rw [← hz]
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ his
    have hi : ρ i = 0 := le_antisymm (not_lt.mp (by simpa [s] using his)) (hρ i)
    simp [hi]
  have hbalance : ∑ i ∈ s, w i • (z-r i) = 0 := by
    calc
      ∑ i ∈ s, w i • (z-r i) = conj (∑ i ∈ s, (ρ i : ℂ) / (z-r i)) := by
        simp only [map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hzi : z-r i ≠ 0 := sub_ne_zero.mpr (hne i)
        simp [w, ← Complex.conj_mul', field]
      _ = 0 := by rw [hzfilter]; simp
  have hcenter : z = s.centerMass w r := by
    calc
      z = s.centerMass w (fun _ => z) := by
        rw [Finset.centerMass, ← Finset.sum_smul, inv_smul_smul₀ hwp.ne']
      _ = s.centerMass w (fun i => z-r i) + s.centerMass w r := by
        simp only [Finset.centerMass, ← smul_add, ← Finset.sum_add_distrib, sub_add_cancel]
      _ = s.centerMass w r := by
        simp only [add_eq_right, Finset.centerMass, hbalance, smul_zero]
  rw [hcenter]
  apply s.centerMass_mem_convexHull hw hwp
  intro i hi
  exact ⟨i, by simpa [s] using hi, rfl⟩