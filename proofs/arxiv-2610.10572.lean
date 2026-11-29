import OMAStatements.S_arxiv_2610_10572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10572.main := by
  intro V _ f v
  classical
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card V + 1) => (f^[t.val]) v) (by simp)
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨i.val, j.val, h, by omega, heq⟩
  · exact ⟨j.val, i.val, h, by omega, heq.symm⟩