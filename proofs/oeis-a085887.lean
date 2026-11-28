import OMAStatements.S_oeis_a085887
import Mathlib

namespace OMA.S_oeis_a085887

lemma a6 : a 6 = 3 := by
  unfold a
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by decide⟩
  · apply le_csInf
    · exact ⟨_, 1, 5, by norm_num, by norm_num, by norm_num, rfl⟩
    · rintro t ⟨r, s, hr, hs, hrs, rfl⟩
      have : r ≤ 5 := by omega
      have hs' : s = 6 - r := by omega
      subst hs'
      interval_cases r <;> decide

end OMA.S_oeis_a085887

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085887.main) := by
  intro h
  have := h.2.2 6 (by decide) (by decide)
  rw [OMA.S_oeis_a085887.a6] at this
  omega
