import OMAStatements.S_wp_map_folding_various_problems_in_map_folding_and_stamp_folding

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : type_of% @OMA.S_wp_map_folding_various_problems_in_map_folding_and_stamp_folding.main := by
  decide +kernel