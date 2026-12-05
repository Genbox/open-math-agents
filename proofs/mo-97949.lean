import OMAStatements.S_mo_97949
open OMA.S_mo_97949

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  let w : Fin 2 → A := ![u 1, v 0]
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨![u 0, u 1, v 0], by simp [w]⟩
  · exact ⟨![u 1, v 0, v 1], by simp [w]⟩
  · intro y hy
    rcases hy.1 with ⟨_, _, h1, h2, _⟩
    rcases hy.2 with ⟨_, h3, h4, h5, _⟩
    funext i
    fin_cases i
    · simpa [w] using h2.symm.trans h1
    · simpa [w] using h4.symm.trans h5