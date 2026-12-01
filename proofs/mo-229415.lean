import OMAStatements.S_mo_229415
import Mathlib

open OMA.S_mo_229415

theorem OMA.solution : type_of% @OMA.S_mo_229415.main := by
  intro a M hM
  have psc : ∀ j : ℕ, Continuous (partialSum a j) := by
    intro j
    unfold partialSum
    exact continuous_finset_sum _ fun k _ => continuous_const.mul (fourier k).continuous
  let Q : ℕ → AddCircle (2 * Real.pi) → Prop := fun j x =>
    1 ≤ j ∧ j ≤ M ∧ ∀ i, 1 ≤ i → i ≤ M → ‖partialSum a i x‖ ≤ ‖partialSum a j x‖
  have hex : ∀ x, ∃ j, Q j x := by
    intro x
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 M) (fun i => ‖partialSum a i x‖)
      ⟨1, Finset.mem_Icc.2 ⟨le_refl _, hM⟩⟩
    rw [Finset.mem_Icc] at hj
    exact ⟨j, hj.1, hj.2, fun i hi1 hiM => hmax i (Finset.mem_Icc.2 ⟨hi1, hiM⟩)⟩
  classical
  have hQmeas : ∀ j, MeasurableSet {x | Q j x} := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ M
    · have : {x | Q j x} = ⋂ i, {x | 1 ≤ i → i ≤ M → ‖partialSum a i x‖ ≤ ‖partialSum a j x‖} := by
        ext x; simp [Q, hj.1, hj.2]
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      by_cases hi : 1 ≤ i ∧ i ≤ M
      · have : {x | 1 ≤ i → i ≤ M → ‖partialSum a i x‖ ≤ ‖partialSum a j x‖}
            = {x | ‖partialSum a i x‖ ≤ ‖partialSum a j x‖} := by
          ext x; simp [hi.1, hi.2]
        rw [this]
        exact measurableSet_le (psc i).norm.measurable (psc j).norm.measurable
      · have : {x | 1 ≤ i → i ≤ M → ‖partialSum a i x‖ ≤ ‖partialSum a j x‖} = Set.univ := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro h1 h2; exact absurd ⟨h1, h2⟩ hi
        rw [this]; exact MeasurableSet.univ
    · have : {x | Q j x} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, Q]
        intro h; exact hj ⟨h.1, h.2.1⟩
      rw [this]; exact MeasurableSet.empty
  let n : AddCircle (2 * Real.pi) → ℕ := fun x => Nat.find (hex x)
  refine ⟨n, ?_, fun x => ?_⟩
  · refine measurable_to_countable' fun j => ?_
    have : n ⁻¹' {j} = {x | Q j x} ∩ ⋂ i ∈ Finset.range j, {x | Q i x}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, n]
      rw [Nat.find_eq_iff]
    rw [this]
    exact (hQmeas j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hQmeas i).compl)
  · have hs := Nat.find_spec (hex x)
    refine ⟨hs.1, hs.2.1, fun j hj1 hjM => hs.2.2 j hj1 hjM, fun j hj1 hjlt => ?_⟩
    have hjM : j ≤ M := le_trans hjlt.le hs.2.1
    have hle := hs.2.2 j hj1 hjM
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      refine Nat.find_min (hex x) hjlt ⟨hj1, hjM, fun i hi1 hiM => ?_⟩
      rw [h]; exact hs.2.2 i hi1 hiM
