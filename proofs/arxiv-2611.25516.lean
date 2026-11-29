import OMAStatements.S_arxiv_2611_25516

open OMA.S_arxiv_2611_25516

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h₁ h₂ h₃ a₁ a₂ a₃ b₁ b₂ b₃ l h0 hp1 hp2 hp3 hq2 hq3
    refine ⟨rfl, rfl, ?_⟩
    intro k
    have hs0 : a₁*b₁+a₂*b₂+a₃*b₃=0 := by linear_combination hp1+hp2+hp3
    have hs1 : h₁*a₁*b₁+h₂*a₂*b₂+h₃*a₃*b₃=0 := by
      linear_combination h₁*hp1+h₂*hp2+h₃*hp3
    have hs3 : h₁^3*a₁*b₁+h₂^3*a₂*b₂+h₃^3*a₃*b₃=0 := by
      linear_combination h₁^3*hp1+h₂^3*hp2+h₃^3*hp3 -
        l*(h₁-h₂)*(h₂-h₃)*(h₃-h₁)*h0
    have hs4 : a₁*b₁*(3*h₁^2+a₁^2+b₁^2)+a₂*b₂*(3*h₂^2+a₂^2+b₂^2)+
        a₃*b₃*(3*h₃^2+a₃^2+b₃^2)=0 := by
      linear_combination (3*h₁^2+a₁^2+b₁^2)*hs0 + a₂*b₂*hq2 + a₃*b₃*hq3
    have hs5 : h₁*a₁*b₁*(h₁^2+a₁^2+b₁^2)+h₂*a₂*b₂*(h₂^2+a₂^2+b₂^2)+
        h₃*a₃*b₃*(h₃^2+a₃^2+b₃^2)=0 := by
      linear_combination (3*h₁^2+a₁^2+b₁^2)*hs1 - 2*hs3 +
        h₂*a₂*b₂*hq2 + h₃*a₃*b₃*hq3
    fin_cases k <;> simp [leftTerms, rightTerms]
    · ring
    · linear_combination 8*hs0
    · linear_combination 24*hs1
    · linear_combination 16*hs4
    · linear_combination 80*hs5