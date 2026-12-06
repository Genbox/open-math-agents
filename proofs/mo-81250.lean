import OMAStatements.S_mo_81250

 theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  constructor
  · intro i
    constructor
    · exact le_min (by norm_num) (le_max_left _ _)
    · exact min_le_left _ _
  · intro f hf
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i)
    obtain ⟨hf0, hf1⟩ := hf i
    by_cases h0 : a i ≤ 0
    · rw [max_eq_left h0, min_eq_right (by norm_num)]
      nlinarith [sq_nonneg (f i)]
    · have h0' : 0 ≤ a i := le_of_not_ge h0
      rw [max_eq_right h0']
      by_cases h1 : a i ≤ 1
      · rw [min_eq_right h1]
        nlinarith [sq_nonneg (f i - a i)]
      · have h1' : 1 ≤ a i := le_of_not_ge h1
        rw [min_eq_left h1']
        nlinarith [sq_nonneg (1-f i)]