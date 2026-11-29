import OMAStatements.S_arxiv_2611_29819
import Mathlib

open OMA.S_arxiv_2611_29819

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29819.main := by
  classical
  intro V _ G hdiam htwo
  have huniv : Resolves G (Finset.univ : Finset V) := by
    intro u v h
    have hh := h v (Finset.mem_univ v)
    have hz : G.edist u v = 0 := by simpa using hh
    exact G.edist_eq_zero_iff.mp hz
  have hset : {k : ℕ | ∃ S : Finset V, S.card = k ∧ Resolves G S}.Nonempty :=
    ⟨_, Finset.univ, rfl, huniv⟩
  obtain ⟨S, hs, hresolve⟩ := Nat.sInf_mem hset
  change S.card = metricDimension G at hs
  let outside : Finset V := Finset.univ \ S
  let code (u : V) := S.filter (fun s => G.Adj u s)
  have hdist {u s : V} (hne : u ≠ s) (hna : ¬ G.Adj u s) : G.edist u s = 2 := by
    apply le_antisymm (hdiam u s)
    have hlt : 1 < G.edist u s := lt_of_not_ge
      (fun h => (G.edist_le_one_iff_adj_or_eq.mp h).elim hna hne)
    simpa only [show (1 : ℕ∞) + 1 = 2 by decide] using Order.add_one_le_of_lt hlt
  have hcount : outside.card ≤ 2 ^ S.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn code ?_ ?_
    · intro u _
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · intro u hu v hv heq
      apply hresolve u v
      intro s hsm
      have hune : u ≠ s := fun h =>
        (Finset.mem_sdiff.mp hu).2 (h ▸ hsm)
      have hvne : v ≠ s := fun h =>
        (Finset.mem_sdiff.mp hv).2 (h ▸ hsm)
      have he : G.Adj u s ↔ G.Adj v s := by
        have hm : s ∈ code u ↔ s ∈ code v := by rw [heq]
        simpa [code, hsm] using hm
      by_cases h : G.Adj u s
      · rw [G.edist_eq_one_iff_adj.mpr h, G.edist_eq_one_iff_adj.mpr (he.mp h)]
      · rw [hdist hune h, hdist hvne (he.not.mp h)]
  have hadd : outside.card + S.card = Fintype.card V := by
    simpa [outside] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hbound : Fintype.card V < 2 ^ (S.card + 1) := by
    have ht := Nat.lt_two_pow_self (n := S.card)
    rw [pow_succ]
    omega
  obtain ⟨u, v, huv⟩ := htwo
  have hpos : 0 < (Fintype.card V : ℝ) := by
    letI : Nonempty V := ⟨u⟩
    exact_mod_cast Fintype.card_pos
  have hreal : (Fintype.card V : ℝ) < (2 : ℝ) ^ (S.card + 1) := by
    exact_mod_cast hbound
  have hlog := Real.log_lt_log hpos hreal
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  rw [← hs, sub_lt_iff_lt_add]
  exact (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 hlog