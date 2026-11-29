import OMAStatements.S_wp_set

open OMA.S_wp_set

private def deal : Finset Card :=
  (Finset.univ.image fun p : ZMod 3 × ZMod 3 => ![p.1,p.2,0,0]) ∪
    {![0,0,1,0], ![1,0,1,0], ![0,0,2,0]}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_wp_set.main := by
  refine ⟨deal, ?_⟩
  decide +kernel