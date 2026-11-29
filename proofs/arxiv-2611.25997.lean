import OMAStatements.S_arxiv_2611_25997

open OMA.S_arxiv_2611_25997

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25997.main := by
  intro L _
  refine ⟨?_, ?_, ?_⟩
  · intro W hW a b ha hb
    by_cases hab : a≤b
    · simpa [inf_eq_left.mpr hab, sup_eq_right.mpr hab] using And.intro ha hb
    · by_cases hba : b≤a
      · simpa [inf_eq_right.mpr hba, sup_eq_left.mpr hba] using And.intro hb ha
      · exact (hW.2 a b hab hba).mp ⟨ha,hb⟩
  · intro l u hlu
    refine ⟨⟨l,⟨le_rfl,hlu⟩⟩, ?_⟩
    intro a b hab hba
    constructor
    · rintro ⟨⟨hla,hau⟩,⟨hlb,hbu⟩⟩
      exact ⟨⟨le_inf hla hlb, le_trans inf_le_left hau⟩,
        ⟨le_trans hla le_sup_left, sup_le hau hbu⟩⟩
    · rintro ⟨⟨hli,hiu⟩,⟨hls,hsu⟩⟩
      exact ⟨⟨le_trans hli inf_le_left, le_trans le_sup_left hsu⟩,
        ⟨le_trans hli inf_le_right, le_trans le_sup_right hsu⟩⟩
  · intro F hF hNE
    refine ⟨hNE, ?_⟩
    intro a b hab hba
    constructor
    · rintro ⟨ha,hb⟩
      constructor
      · apply Set.mem_sInter.mpr
        intro W hW
        exact ((hF W hW).2 a b hab hba).mp ⟨Set.mem_sInter.mp ha W hW, Set.mem_sInter.mp hb W hW⟩ |>.1
      · apply Set.mem_sInter.mpr
        intro W hW
        exact ((hF W hW).2 a b hab hba).mp ⟨Set.mem_sInter.mp ha W hW, Set.mem_sInter.mp hb W hW⟩ |>.2
    · rintro ⟨hi,hs⟩
      constructor
      · apply Set.mem_sInter.mpr
        intro W hW
        exact ((hF W hW).2 a b hab hba).mpr ⟨Set.mem_sInter.mp hi W hW, Set.mem_sInter.mp hs W hW⟩ |>.1
      · apply Set.mem_sInter.mpr
        intro W hW
        exact ((hF W hW).2 a b hab hba).mpr ⟨Set.mem_sInter.mp hi W hW, Set.mem_sInter.mp hs W hW⟩ |>.2