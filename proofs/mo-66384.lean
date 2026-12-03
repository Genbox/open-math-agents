import OMAStatements.S_mo_66384

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_66384.main := by
  intro V _ _ G _ o D hD hdeg hdist
  let S := G.neighborFinset o
  let T := S.biUnion (fun v => (G.neighborFinset v).erase o)
  have hcover : (univ : Finset V) ⊆ insert o (S ∪ T) := by
    intro x hx
    by_cases hxo : x = o
    · simp [hxo]
    · simp only [mem_insert, hxo, false_or, mem_union]
      rcases hdist o x (Ne.symm hxo) with ha | ⟨w, haw, hwx⟩
      · left
        exact (G.mem_neighborFinset o x).2 ha
      · right
        apply mem_biUnion.mpr
        refine ⟨w, (G.mem_neighborFinset o w).2 haw, ?_⟩
        exact mem_erase.mpr ⟨hxo, (G.mem_neighborFinset w x).2 hwx⟩
  have hS : S.card ≤ D := hdeg o
  have hT : T.card ≤ S.card * (D-1) := by
    apply card_biUnion_le_card_mul
    intro v hv
    have hvadj : G.Adj o v := (G.mem_neighborFinset o v).1 hv
    have ho : o ∈ G.neighborFinset v := (G.mem_neighborFinset v o).2 hvadj.symm
    rw [card_erase_of_mem ho]
    exact Nat.sub_le_sub_right (hdeg v) 1
  have hn : Fintype.card V ≤ 1 + S.card + T.card := by
    have hh := card_le_card hcover
    have hi := card_insert_le o (S ∪ T)
    have hu := card_union_le S T
    simp only [card_univ] at hh
    omega
  nlinarith [Nat.mul_le_mul_right (D-1) hS, Nat.sub_add_cancel hD]