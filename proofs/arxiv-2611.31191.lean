import OMAStatements.S_arxiv_2611_31191
import Mathlib

open OMA.S_arxiv_2611_31191

private theorem opposite (x y : ZMod 4) (h : CycleStep x y) :
    y ≠ x + 2 ∧ CycleStep (x + 2) (y + 2) := by
  revert x y
  unfold CycleStep
  decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31191.main := by
  intro V _ G cycle retract hedge hfix hmap
  have hstep {x y : V} (h : Step G x y) : CycleStep (retract x) (retract y) := by
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact hmap _ _ h
  have lift_step {i j : ZMod 4} (h : CycleStep i j) : Step G (cycle i) (cycle j) := by
    rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hedge _)
    · exact Or.inr (by simpa using (hedge (i - 1)).symm)
  have avoid (k : ℕ) (c : V) :
      ¬ CapturesWithin G k c (cycle (retract c + 2)) := by
    induction k generalizing c with
    | zero =>
      intro h
      have he := congrArg retract h
      rw [hfix] at he
      exact (opposite (retract c) (retract c) (Or.inl rfl)).1 he
    | succ k ih =>
      intro h
      rcases h with heq | ⟨c', hc', heq | hwin⟩
      · have he := congrArg retract heq
        rw [hfix] at he
        exact (opposite (retract c) (retract c) (Or.inl rfl)).1 he
      · have he := congrArg retract heq
        rw [hfix] at he
        exact (opposite (retract c) (retract c') (hstep hc')).1 he
      · exact ih c' (hwin _ (lift_step (opposite _ _ (hstep hc')).2))
  rintro ⟨initial, hwin⟩
  obtain ⟨k, hk⟩ := hwin (cycle (retract initial + 2))
  exact avoid k initial hk