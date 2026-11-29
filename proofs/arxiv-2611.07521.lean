import OMAStatements.S_arxiv_2611_07521
import Mathlib
open OMA.S_arxiv_2611_07521

private lemma evenIter {R : Type} [Ring R] (a : R) (j : ℕ) :
    (step^[2*j]) ((-1 : R),a) = (-1,(g^[j]) a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : 2*(j+1) = 2+2*j := by omega
    rw [he, Function.iterate_add_apply, ih]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [step, g, Prod.fst, Prod.snd]
    congr 1 <;> noncomm_ring

private lemma oddIter {R : Type} [Ring R] (a : R) (j : ℕ) :
    (step^[2*j+1]) ((-1 : R),a) = ((g^[j]) a-1,-(g^[j]) a) := by
  rw [Function.iterate_succ_apply', evenIter]
  simp [step, sub_eq_add_neg, add_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_07521.main := by
  intro R _ a m hm hp
  obtain ⟨hperiod,hminimal⟩ := hp
  have hne : a ≠ 0 := by
    intro ha
    have h := hminimal 1 (by omega) (by omega)
    apply h
    simp [ha,g]
  have h0 (j : ℕ) : (g^[j]) (0 : R) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [g]
  have hnever (j : ℕ) (hj : j < m) : (g^[j]) a ≠ 0 := by
    intro hz
    have hi : m = (m-j)+j := by omega
    rw [hi, Function.iterate_add_apply, hz, h0] at hperiod
    exact hne hperiod.symm
  constructor
  · rw [evenIter, hperiod]
  · intro q hq hqm hqeq
    have hr : q % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases hmod : q%2
    · have hqform : q = 2*(q/2) := by omega
      rw [hqform, evenIter] at hqeq
      have ht : (g^[q/2]) a = a := by simpa using congrArg Prod.snd hqeq
      have hj0 : 0 < q/2 := by omega
      have hjm : q/2 < m := by omega
      exact (hminimal (q/2) hj0 hjm) ht
    · have hqform : q = 2*(q/2)+1 := by omega
      rw [hqform, oddIter] at hqeq
      have ht : (g^[q/2]) a = 0 := by
        have h := congrArg Prod.fst hqeq
        exact sub_eq_iff_eq_add.mp h |>.trans (by simp)
      have hjm : q/2 < m := by omega
      exact (hnever (q/2) hjm) ht