import OMAStatements.S_mo_10449

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  classical
  intro A B _ _ _ _ _ _
  letI : Finite B := Module.finite_of_finite (R := A)
  letI := Fintype.ofFinite B
  let q : Polynomial B := ∏ b : B, (X - C b)
  have hq : q.Monic := monic_prod_X_sub_C id Finset.univ
  have hX : (X : Polynomial B).Monic := monic_X
  have hm : (X*q).Monic := hX.mul hq
  have hdeg : (1 : Polynomial B).degree < (X*q).degree := by
    rw [degree_one, degree_eq_natDegree hm.ne_zero, hX.natDegree_mul hq, natDegree_X]
    positivity
  refine ⟨X*q - 1, hm.sub_of_left hdeg, ?_⟩
  intro b
  have hv : q.eval b = 0 := by
    unfold q
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp
  simp [hv]