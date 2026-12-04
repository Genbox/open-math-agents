import OMAStatements.S_mo_235203

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  constructor
  · intro a
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  · intro z
    constructor
    · intro h
      by_contra hz
      have hu : IsUnit (-z) := isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)
      have hbad := h 1 (-z) hu
      simpa using hbad
    · intro hz a u hu
      subst z
      simpa using hu