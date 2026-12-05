import OMAStatements.S_mo_416163
open OMA.S_mo_416163

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  constructor
  · intro g a hg
    have hg' : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hg
    simp only [hyper, act1, act2, act3, Fin.sum_univ_two]
    constructor <;> [skip; constructor] <;> linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) *
        ((a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0)^2 -
         4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) * (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0)) * hg'
  · refine ⟨fun i j k => if i = j ∧ j = k then 1 else 0, fun _ _ _ => 0, ?_⟩
    norm_num [hyper]