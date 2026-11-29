import OMAStatements.S_arxiv_2610_06200
import Mathlib

open OMA.S_arxiv_2610_06200

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06200.main := by
  intro R _
  constructor
  · intro rev a b ⟨k, hunit, hcentral, hq⟩
    have hzero : a*(b*(a*b-k)) = 0 := by
      calc
        a*(b*(a*b-k)) = (a*b)*(a*b) - (a*b)*k := by noncomm_ring
        _ = k*(a*b) - (a*b)*k := by rw [hq]
        _ = 0 := by rw [hcentral (a*b)]; abel
    have hz := rev a (b*(a*b-k)) hzero
    refine ⟨k, hunit, hcentral, ?_⟩
    have he : (b*a)*(b*a)-k*(b*a) = (b*(a*b-k))*a := by
      calc
        (b*a)*(b*a)-k*(b*a) = b*(a*b)*a-(k*b)*a := by noncomm_ring
        _ = (b*(a*b-k))*a := by rw [hcentral b]; noncomm_ring
    rw [hz] at he
    exact sub_eq_zero.mp he
  · intro preserve a b hab
    have hq0 : quasi (a*b) := by
      rw [hab]
      exact ⟨1, isUnit_one, by simp, by simp⟩
    obtain ⟨k, hunit, hcentral, hq⟩ := preserve a b hq0
    have hnil : (b*a)*(b*a) = 0 := by
      calc
        (b*a)*(b*a) = b*(a*b)*a := by noncomm_ring
        _ = 0 := by rw [hab]; simp
    have hzero : k*(b*a) = 0 := by rw [← hq, hnil]
    exact hunit.mul_left_cancel (by simpa using hzero)