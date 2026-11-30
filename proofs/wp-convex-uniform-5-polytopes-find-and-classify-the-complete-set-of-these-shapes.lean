import OMAStatements.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes

open OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes

theorem OMA.solution : type_of% @OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes.main := by
  constructor
  · intro i
    fin_cases i <;> norm_num [vertex,Fin.sum_univ_succ,Fin.succ]
  constructor
  · intro g hz h i
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    simp [Fin.sum_univ_succ,vertex] at h0 h1 h2 h3 h4 h5
    simp [Fin.sum_univ_succ] at hz
    have z0 : g 0 = 0 := by linarith [hz,h0]
    have z1 : g 1 = 0 := by linarith [hz,h1]
    have z2 : g 2 = 0 := by linarith [hz,h2]
    have z3 : g 3 = 0 := by linarith [hz,h3]
    have z4 : g 4 = 0 := by linarith [hz,h4]
    have z5 : g 5 = 0 := by linarith [hz,h5]
    fin_cases i <;> assumption
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [vertex,Fin.sum_univ_succ,Fin.succ] at *
  · intro i j
    exact ⟨Equiv.swap i j, fun k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [vertex,Equiv.swap_apply_def]⟩