import OMAStatements.S_wp_tic_tac_toe_variants

open OMA.S_wp_tic_tac_toe_variants

private def second : Cell → Cell :=
  ![1,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,3,0,5]

private def third : Cell → Cell :=
  ![4,3,4,1,1,1,0,1,0,1,1,1,1,0,2,1,6,8,0,1,0,1,18,20,0,24,2]

private def threatOne : Cell → Cell :=
  ![7,6,7,2,2,2,2,2,2,2,2,2,2,0,1,2,3,4,2,2,2,2,8,6,6,2,8]

private def threatTwo : Cell → Cell :=
  ![22,23,22,25,25,25,26,25,26,25,25,25,25,0,24,25,20,18,26,25,26,25,9,10,26,12,24]

private def opposite (x : Cell) : Cell := 26-x

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
private theorem unblocked :
    ∀ o : Cell, o ≠ centre →
      let x := second o
      let w := opposite x
      x ∉ [centre,o] ∧ w ∉ [centre,o,x] ∧ row centre x w = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
private theorem blocked :
    ∀ o : Cell, o ≠ centre →
      let x := second o
      let y := opposite x
      let z := third o
      let u := threatOne o
      let v := threatTwo o
      z ∉ [centre,o,x,y] ∧ u ∉ [centre,o,x,y,z] ∧ v ∉ [centre,o,x,y,z] ∧ u ≠ v ∧
        rowInFour centre x z u = true ∧ rowInFour centre x z v = true ∧
        ∀ r : Cell, r ∉ [centre,o,x,y,z] → row o y r = false := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_wp_tic_tac_toe_variants.main := by
  intro o ho
  obtain ⟨hx, hw, hr⟩ := unblocked o ho
  refine ⟨second o, hx, ?_⟩
  intro y hy
  by_cases he : y = opposite (second o)
  · subst y
    obtain ⟨hz, hu, hv, hne, hru, hrv, hs⟩ := blocked o ho
    refine ⟨third o, hz, Or.inr (fun r hlegal => ⟨hs r hlegal, ?_⟩)⟩
    by_cases h : threatOne o = r
    · refine ⟨threatTwo o, ?_, hrv⟩
      change threatTwo o ∉ [centre,o,second o,opposite (second o),third o] ++ [r]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hv, fun e => hne (h.trans e.symm)⟩
    · refine ⟨threatOne o, ?_, hru⟩
      change threatOne o ∉ [centre,o,second o,opposite (second o),third o] ++ [r]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hu, h⟩
  · refine ⟨opposite (second o), ?_, Or.inl hr⟩
    change opposite (second o) ∉ [centre,o,second o] ++ [y]
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hw, Ne.symm he⟩