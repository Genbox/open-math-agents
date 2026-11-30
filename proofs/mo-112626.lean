import OMAStatements.S_mo_112626
import Mathlib

open OMA.S_mo_112626

theorem OMA.solution : type_of% @OMA.S_mo_112626.main := by
  classical
  intro V G edges hG he
  obtain ⟨col⟩ := hG
  refine ⟨fun v => decide ((col v).val < 2), fun e hmem => ?_⟩
  obtain ⟨h3, hcl⟩ := he e hmem
  obtain ⟨a, b, c, hab, hac, hbc, hE⟩ := Finset.card_eq_three.mp h3
  rw [hE] at hcl ⊢
  have hA : G.Adj a b := hcl (by simp) (by simp) hab
  have hB : G.Adj a c := hcl (by simp) (by simp) hac
  have hC : G.Adj b c := hcl (by simp) (by simp) hbc
  have h1 := col.valid hA
  have h2 := col.valid hB
  have h3 := col.valid hC
  have ha := (col a).isLt
  have hb := (col b).isLt
  have hc := (col c).isLt
  have n1 : (col a).val ≠ (col b).val := fun h => h1 (Fin.ext h)
  have n2 : (col a).val ≠ (col c).val := fun h => h2 (Fin.ext h)
  have n3 : (col b).val ≠ (col c).val := fun h => h3 (Fin.ext h)
  by_cases p : (col a).val < 2 <;> by_cases q : (col b).val < 2 <;> by_cases r : (col c).val < 2
  all_goals first
    | omega
    | (refine ⟨a, by simp, b, by simp, ?_⟩; simp [p, q]; done)
    | (refine ⟨a, by simp, c, by simp, ?_⟩; simp [p, r]; done)
    | (refine ⟨b, by simp, c, by simp, ?_⟩; simp [q, r]; done)
