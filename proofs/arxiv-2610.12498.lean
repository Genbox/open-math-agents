import OMAStatements.S_arxiv_2610_12498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12498.main := by
  intro a₀ a₁ a₂
  dsimp only
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg a₁]
  · constructor
    · intro h
      rcases h with h | h
      · exfalso
        nlinarith [sq_nonneg a₁]
      · exact h
    · intro h
      exact Or.inr h