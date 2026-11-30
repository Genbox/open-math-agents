import OMAStatements.S_mo_397839
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397839.main) := by
  intro h
  have key := h (Fin 3 × Bool) Prod.fst
    (fun x y => if x.1 = y.1 then x else (-(x.1 + y.1), x.2))
    ⟨?_, ?_, ?_⟩ (0, true) (1, false)
  · revert key; decide
  · intro c; exact ⟨(c, true), rfl⟩
  · decide
  · decide
