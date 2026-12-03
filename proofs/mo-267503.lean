import OMAStatements.S_mo_267503

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  constructor
  · have hp : Summable (fun n : ℕ => 1/(n : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hi : Function.Injective (fun n : ℕ => n+1) := by intro a b h; dsimp at h; omega
    have hs := hp.comp_injective hi
    simpa [Function.comp_def, Nat.cast_add, one_div, inv_pow] using hs
  · intro h
    have ht := h.tendsto_atTop_zero
    have he : ∀ᶠ n : ℕ in atTop, ((n : ℝ)/((n : ℝ)+1))^2 < 1/8 :=
      (tendsto_order.1 ht).2 (1/8) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.1 he
    let n := max N 1
    have hn : 1 ≤ n := le_max_right _ _
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsmall := hN n (le_max_left _ _)
    have hfrac : (1/2 : ℝ) ≤ (n : ℝ)/((n : ℝ)+1) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith
    nlinarith