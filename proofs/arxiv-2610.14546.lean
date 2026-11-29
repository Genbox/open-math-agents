import OMAStatements.S_arxiv_2610_14546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14546.main := by
  constructor
  · intro a ha h
    rw [h.1] at ha
    norm_num at ha
  · intro a b c d ha hb hc hd h
    let u := a*d
    let v := b*c
    have h1 : u-v=1 := h.1
    have h3 : u^3-v^3=1 := by
      simpa [u, v, mul_pow] using h.2
    have hu : u = v+1 := by omega
    rw [hu] at h3
    have hz : v*(v+1)=0 := by nlinarith
    have hv : v=0 ∨ v+1=0 := mul_eq_zero.mp hz
    have habs : 1 < |v| := by
      dsimp [v]
      rw [abs_mul]
      nlinarith [abs_nonneg b, abs_nonneg c]
    rcases hv with hv | hv
    · rw [hv] at habs
      norm_num at habs
    · have hv' : v = -1 := by omega
      rw [hv'] at habs
      norm_num at habs