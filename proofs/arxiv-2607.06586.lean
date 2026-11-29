import OMAStatements.S_arxiv_2607_06586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06586.main := by
  intro u v D huv hD
  have hne : v-u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hid (Y : ℝ) : 1+(4/(v-u)^2)*(Y-u)*(Y-v) = ((2*Y-u-v)/(v-u))^2 := by
    field_simp
    ring
  constructor
  · constructor
    · rintro ⟨a,b,h⟩
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have hA : a^2 = D := by nlinarith [h0,h1,h2]
      have hB : 2*a*b = -D*(u+v) := by nlinarith [h0,h1,h2]
      have hC : b^2 = 1+D*u*v := by nlinarith [h0]
      have hd : D^2*(v-u)^2 = 4*D := by
        have hs := congrArg (fun t : ℝ => t^2) hB
        have hsA := congrArg (fun t : ℝ => 4*b^2*t) hA
        have hsC := congrArg (fun t : ℝ => 4*D*t) hC
        nlinarith [hs, hsA, hsC]
      apply (eq_div_iff (pow_ne_zero 2 hne)).2
      nlinarith [hd]
    · intro he
      subst D
      refine ⟨2/(v-u), -(u+v)/(v-u), ?_⟩
      intro Y
      have h := hid Y
      convert h using 1 <;> field_simp <;> ring
  · exact hid