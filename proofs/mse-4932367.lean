import OMAStatements.S_mse_4932367

open OMA.S_mse_4932367

private theorem oneStep {n : ℕ} (M : Rule n) (c : Configuration n) :
    step (extend M) (lift c) = lift (step M c) := by
  rcases c with ⟨tape,head,state⟩
  cases state with
  | none => rfl
  | some q =>
    have h : q.val < n := q.isLt
    rcases e : M q (tape head) with ⟨color,right,s⟩
    simp [step,lift,extend,h,e]

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  have h : run (extend M) (lift c) t = lift (run M c t) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,run,ih,oneStep]
  refine ⟨h,?_⟩
  rw [h]
  change (run M c t).state.map Fin.castSucc = none ↔ (run M c t).state = none
  cases (run M c t).state <;> simp