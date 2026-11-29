import OMAStatements.S_mo_308954

open OMA.S_mo_308954 Filter

private abbrev L := lp (fun _ : ℕ => ℝ) 1
private abbrev X := L × ℝ

private noncomputable def e (n : ℕ) : X := (lp.single 1 n 1, 0)

private noncomputable def g (n : ℕ) : X →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).comp (ContinuousLinearMap.fst ℝ L ℝ)

private noncomputable def f (n : ℕ) : X →L[ℝ] ℝ :=
  g n + (n : ℝ) • ContinuousLinearMap.snd ℝ L ℝ

private theorem ge (m n : ℕ) : g m (e n) = if m = n then 1 else 0 := by
  classical
  change (lp.single (E := fun _ : ℕ => ℝ) 1 n 1) m = _
  by_cases h : m = n
  · subst m
    simp
  · simp [lp.single_apply, h]

private theorem basic : IsBasicSequence e := by
  intro x hx
  have hspan : (Submodule.span ℝ (Set.range e) : Set X) ⊆ {z : X | z.2 = 0} := by
    change Submodule.span ℝ (Set.range e) ≤ (ContinuousLinearMap.snd ℝ L ℝ).ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rfl
  have hclosed : IsClosed {z : X | z.2 = 0} := isClosed_singleton.preimage continuous_snd
  have hzero : x.2 = 0 := hclosed.closure_subset_iff.mpr hspan hx
  refine ⟨fun i => x.1 i, ?_, ?_⟩
  · have hs := (lp.hasSum_single (p := 1) (by simp) x.1).tendsto_sum_nat
    have hh := hs.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
    have hz : (x.1, (0 : ℝ)) = x := Prod.ext rfl hzero.symm
    rw [hz] at hh
    convert hh using 1
    funext N
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ L ℝ) (∑ i ∈ Finset.range N, x.1 i • e i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change x.1 i • lp.single (E := fun _ : ℕ => ℝ) 1 i 1 = lp.single 1 i (x.1 i)
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    · change (ContinuousLinearMap.snd ℝ L ℝ) (∑ i ∈ Finset.range N, x.1 i • e i) = 0
      rw [map_sum]
      simp [e]
  · intro c hc
    funext i
    have hh := (g i).continuous.continuousAt.tendsto.comp hc
    have hEq : (fun N => g i (∑ n ∈ Finset.range N, c n • e n)) =ᶠ[atTop] fun _ => c i := by
      filter_upwards [eventually_gt_atTop i] with N hi
      rw [map_sum, Finset.sum_eq_single i]
      · simp [ge]
      · intro j _ hj
        simp [ge, Ne.symm hj]
      · exact (fun h => (h (Finset.mem_range.mpr hi)).elim)
    exact tendsto_nhds_unique (hh.congr' hEq) tendsto_const_nhds |>.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308954.main) := by
  intro h
  have hbi (m n : ℕ) : f m (e n) = if m = n then 1 else 0 := by
    simpa [f, e] using ge m n
  obtain ⟨C, hC⟩ := (h X e f hbi).mp basic
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let z : X := (0, 1)
  have hx : g n (S e f (n + 1) z) = (n : ℝ) := by
    simp only [S, sum_apply, map_sum]
    rw [Finset.sum_eq_single n]
    · have hg : g n z = 0 := by simp [g, z]
      simp [f, hg, z, ContinuousLinearMap.smulRight_apply, ge]
    · intro j _ hj
      simp [ContinuousLinearMap.smulRight_apply, ge, Ne.symm hj]
    · simp
  have hl := lp.norm_apply_le_norm (p := 1) (by simp) (S e f (n + 1) z).1 n
  change ‖g n (S e f (n + 1) z)‖ ≤ _ at hl
  rw [hx, Real.norm_natCast] at hl
  have hval : ‖S e f (n + 1) z‖ ≤ C := by
    simpa [z, Prod.norm_def] using (S e f (n + 1)).le_opNorm z |>.trans
      (mul_le_mul_of_nonneg_right (hC (n + 1)) (norm_nonneg z))
  exact (not_le_of_gt hn) (hl.trans ((norm_fst_le _) |>.trans hval))