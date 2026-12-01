import OMAStatements.S_mo_204275

open OMA.S_mo_204275

theorem OMA.solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  have h : 1 + s ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hw : 1 + w s t ≠ 0 := by
    unfold w
    have he : 1 + (1 - s ^ 2 - t ^ 2) / (1 + s ^ 2 + t ^ 2) = 2 / (1 + s ^ 2 + t ^ 2) := by
      field_simp
      <;> ring
    rw [he]
    positivity
  constructor
  · unfold u v w
    field_simp
    <;> ring
  constructor
  · unfold u w
    field_simp
    <;> ring
  · unfold v w
    field_simp
    <;> ring