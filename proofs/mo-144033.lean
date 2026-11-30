import OMAStatements.S_mo_144033
import Mathlib

noncomputable def Gfun (k : ℂ) (u : ℝ) : ℂ :=
  if u = 0 then 0 else ((((u⁻¹ - 1 : ℝ) : ℂ) - k ^ 2) ^ (2⁻¹ : ℂ))⁻¹

theorem w_slit (k : ℂ) (hk : k.im ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    (((t : ℝ) : ℂ) - k ^ 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : k.re = 0
  · left
    simp [pow_two, h]
    have : 0 < k.im * k.im := mul_self_pos.mpr hk
    nlinarith
  · right
    simp only [pow_two, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, zero_sub]
    intro h2
    have : k.re * k.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact h h3
    · exact hk h3

theorem G_norm_sq (k : ℂ) (u : ℝ) (hu : 0 < u) (hw : (((u⁻¹ - 1 : ℝ) : ℂ) - k ^ 2) ≠ 0) :
    ‖Gfun k u‖ ^ 2 = ‖(((u⁻¹ - 1 : ℝ) : ℂ) - k ^ 2)‖⁻¹ := by
  set w : ℂ := (((u⁻¹ - 1 : ℝ) : ℂ) - k ^ 2) with hwdef
  have h2 : (w ^ (2⁻¹ : ℂ)) ^ 2 = w := by
    have := Complex.cpow_nat_inv_pow w (n := 2) (by norm_num)
    simpa using this
  have : Gfun k u = (w ^ (2⁻¹ : ℂ))⁻¹ := by simp [Gfun, hu.ne', hwdef]
  rw [this, norm_inv, inv_pow, ← norm_pow, h2]

theorem G_cont (k : ℂ) (hk : k.im ≠ 0) : ContinuousOn (Gfun k) (Set.Icc 0 1) := by
  intro u hu
  by_cases h0 : u = 0
  · subst h0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set M : ℝ := ε⁻¹ ^ 2 + 1 + ‖k ^ 2‖ with hM
    have hMpos : 0 < M := by positivity
    refine ⟨M⁻¹, inv_pos.mpr hMpos, ?_⟩
    intro v hv hdist
    by_cases hv0 : v = 0
    · subst hv0; rw [dist_self]; exact hε
    have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
    have hvM : v < M⁻¹ := by simpa [abs_of_pos hvpos] using hdist
    have hinv : M < v⁻¹ := by
      rw [lt_inv_comm₀ hMpos hvpos]; exact hvM
    set w : ℂ := (((v⁻¹ - 1 : ℝ) : ℂ) - k ^ 2) with hwdef
    have hwre : ε⁻¹ ^ 2 < ‖w‖ := by
      have h1 : (v⁻¹ - 1 : ℝ) - ‖k ^ 2‖ ≤ ‖w‖ := by
        have := norm_sub_norm_le (((v⁻¹ - 1 : ℝ) : ℂ)) (k ^ 2)
        have h3 : ‖(((v⁻¹ - 1 : ℝ) : ℂ))‖ = |v⁻¹ - 1| := by rw [Complex.norm_real, Real.norm_eq_abs]
        have h4 : v⁻¹ - 1 ≤ |v⁻¹ - 1| := le_abs_self _
        rw [hwdef]; linarith
      have : ε⁻¹ ^ 2 + 1 + ‖k ^ 2‖ < v⁻¹ := hinv
      linarith
    have hwne : w ≠ 0 := by
      intro h
      have h0' : 0 < ε⁻¹ ^ 2 := by positivity
      rw [h, norm_zero] at hwre; linarith
    have hsq := G_norm_sq k v hvpos hwne
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    have : ‖Gfun k v‖ ^ 2 < ε ^ 2 := by
      have h7 : ‖w‖⁻¹ < (ε⁻¹ ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) hwre
      have h6 : ‖w‖⁻¹ < ε ^ 2 := by simpa [inv_pow] using h7
      rw [hsq]; exact h6
    have h5 : ‖Gfun k v‖ < ε := by
      by_contra hcon; push_neg at hcon
      nlinarith [norm_nonneg (Gfun k v)]
    simpa [Gfun, dist_eq_norm] using h5
  · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
    have hev : Gfun k =ᶠ[nhds u] fun v => ((((v⁻¹ - 1 : ℝ) : ℂ) - k ^ 2) ^ (2⁻¹ : ℂ))⁻¹ := by
      filter_upwards [lt_mem_nhds hupos] with v hv
      simp [Gfun, hv.ne']
    apply ContinuousAt.continuousWithinAt
    rw [continuousAt_congr hev]
    have hs : (((u⁻¹ - 1 : ℝ) : ℂ) - k ^ 2) ∈ Complex.slitPlane :=
      w_slit k hk _ (by
        have : 1 ≤ u⁻¹ := one_le_inv_iff₀.mpr ⟨hupos, hu.2⟩
        linarith)
    have hne : (((u⁻¹ - 1 : ℝ) : ℂ) - k ^ 2) ≠ 0 := Complex.slitPlane_ne_zero hs
    have hc : ContinuousAt (fun v : ℝ => (((v⁻¹ - 1 : ℝ) : ℂ) - k ^ 2)) u := by
      have : ContinuousAt (fun v : ℝ => v⁻¹ - 1) u := by
        exact (continuousAt_inv₀ hupos.ne').sub continuousAt_const
      exact (Complex.continuous_ofReal.continuousAt.comp this).sub continuousAt_const
    have hp : ContinuousAt (fun v : ℝ => (((v⁻¹ - 1 : ℝ) : ℂ) - k ^ 2) ^ (2⁻¹ : ℂ)) u :=
      ContinuousAt.comp (g := fun z : ℂ => z ^ (2⁻¹ : ℂ)) (continuousAt_cpow_const hs) hc
    refine hp.inv₀ ?_
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact hne h.1

theorem OMA.solution : type_of% @OMA.S_mo_144033.main := by
  intro k hk ε hε
  have hG := G_cont k hk
  have hre : ContinuousOn (fun u => (Gfun k u).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hG
  have him : ContinuousOn (fun u => (Gfun k u).im) (Set.Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn hG
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hre (ε / 2) (by positivity)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _ him (ε / 2) (by positivity)
  refine ⟨p, q, fun x => ?_⟩
  set u := OMA.S_mo_144033.compactCoordinate x with hu
  have hupos : 0 < u := by rw [hu, OMA.S_mo_144033.compactCoordinate]; positivity
  have hule : u ≤ 1 := by
    rw [hu, OMA.S_mo_144033.compactCoordinate]
    apply inv_le_one_of_one_le₀; nlinarith [sq_nonneg x]
  have hmem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hupos.le, hule⟩
  have hGu : Gfun k u = OMA.S_mo_144033.inverseRoot k x := by
    have : u⁻¹ - 1 = x ^ 2 := by
      rw [hu, OMA.S_mo_144033.compactCoordinate, inv_inv]; ring
    simp [Gfun, hupos.ne', OMA.S_mo_144033.inverseRoot, this]
  rw [← hGu]
  have h1 := hp u hmem
  have h2 := hq u hmem
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero,
    Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
  have := abs_lt.mp h1
  have := abs_lt.mp h2
  have e1 : |Polynomial.eval u p - (Gfun k u).re| < ε / 2 := h1
  have e2 : |Polynomial.eval u q - (Gfun k u).im| < ε / 2 := h2
  linarith
