import OMAStatements.S_mo_194567
import Mathlib

open OMA.S_mo_194567

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  constructor
  · simpa only [SimpleGraph.card_neighborSet_eq_degree] using h.regular v
  · intro w
    let e : ((G.induce (G.neighborSet v)).neighborSet w) ≃ G.commonNeighbors v w :=
      { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        left_inv := by intro z; rfl
        right_inv := by intro z; rfl }
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    rw [Fintype.card_congr e]
    exact h.of_adj v w.1 w.2