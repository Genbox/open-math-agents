import OMAStatements.S_mo_168669
open OMA.S_mo_168669

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  have hp : pos = Set.range (fun y : ℝ => (Real.sqrt (1+y^2), y)) := by
    ext ⟨x,y⟩
    simp only [pos, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hx⟩
      refine ⟨y, ?_, rfl⟩
      have hs : (Real.sqrt (1+y^2))^2 = 1+y^2 := Real.sq_sqrt (by positivity)
      have hsp : 0 ≤ Real.sqrt (1+y^2) := Real.sqrt_nonneg _
      nlinarith
    · rintro ⟨z, rfl, rfl⟩
      constructor
      · rw [Real.sq_sqrt (by positivity)]; ring
      · exact Real.sqrt_pos.2 (by positivity)
  have hn : neg = Set.range (fun y : ℝ => (-Real.sqrt (1+y^2), y)) := by
    ext ⟨x,y⟩
    simp only [neg, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hx⟩
      refine ⟨y, ?_, rfl⟩
      have hs : (Real.sqrt (1+y^2))^2 = 1+y^2 := Real.sq_sqrt (by positivity)
      have hsp : 0 ≤ Real.sqrt (1+y^2) := Real.sqrt_nonneg _
      nlinarith
    · rintro ⟨z, rfl, rfl⟩
      constructor
      · rw [neg_sq, Real.sq_sqrt (by positivity)]; ring
      · have := Real.sqrt_pos.2 (show 0 < 1+z^2 by positivity)
        linarith
  constructor
  · rw [hp]
    exact isConnected_range (by fun_prop)
  constructor
  · rw [hn]
    exact isConnected_range (by fun_prop)
  constructor
  · apply Set.disjoint_left.2
    rintro ⟨x,y⟩ hp hn
    exact (not_lt_of_ge (le_of_lt hp.2)) hn.2
  · ext ⟨x,y⟩
    simp only [Set.mem_union, pos, neg, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    · intro h
      have hx : x ≠ 0 := by intro hz; subst x; nlinarith [sq_nonneg y]
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · exact Or.inr ⟨h,hneg⟩
      · exact Or.inl ⟨h,hpos⟩