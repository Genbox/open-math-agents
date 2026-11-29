import OMAStatements.S_arxiv_2609_09534

open OMA.S_arxiv_2609_09534

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09534.main := by
  intro q r Δ hq hr hrmax hΔ
  by_cases h : r < q
  · simp only [theta, if_pos h]
    constructor
    · rintro ⟨a,b,hab,hgap,ha,haq,hb,hbq⟩
      omega
    · intro hgap
      exact ⟨r,0,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · simp only [theta, if_neg h]
    constructor
    · rintro ⟨a,b,hab,hgap,ha,haq,hb,hbq⟩
      omega
    · intro hgap
      exact ⟨q-1,r-(q-1),by omega,by omega,by omega,by omega,by omega,by omega⟩