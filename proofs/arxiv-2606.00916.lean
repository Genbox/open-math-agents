import OMAStatements.S_arxiv_2606_00916
import Mathlib
open OMA.S_arxiv_2606_00916

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_00916.main := by
  intro A L _ _
  constructor
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [overflowAdd, add_assoc, sup_assoc]
  constructor
  · intro x y
    cases x <;> cases y <;> simp [overflowAdd, add_comm, sup_comm]
  · intro x
    cases x <;> simp [overflowAdd]