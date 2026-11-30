import OMAStatements.S_mo_412045

open OMA.S_mo_412045

theorem OMA.solution : type_of% @OMA.S_mo_412045.main := by
  intro a b c d ha hc
  have h (x : ℝ) : affcomm a b c d x = x + (a * d + b - d - b * c) / (a * c) := by
    unfold affcomm
    field_simp
    ring
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply, ih, h]
    push_cast
    ring