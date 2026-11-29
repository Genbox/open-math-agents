import OMAStatements.S_arxiv_2611_11154

open OMA.S_arxiv_2611_11154

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_11154.main := by
  classical
  intro L _ _ _
  constructor
  · intro h ⟨j, t, a, b, _, hj, ha, hb, hmeet, hjoin, _⟩
    have hta : t ≤ a := hmeet ▸ inf_le_left
    have htb : t ≤ b := hmeet ▸ inf_le_right
    exact (h j hj t a b hta htb hjoin).elim ha.lt.ne hb.lt.ne
  · intro h
    unfold Consistent IrreducibleAbove
    intro j hj x u v hxu hxv huv
    by_contra hn
    push Not at hn
    have hu : u < x ⊔ j := (huv ▸ le_sup_left).lt_of_ne hn.1
    have hv : v < x ⊔ j := (huv ▸ le_sup_right).lt_of_ne hn.2
    obtain ⟨a, hua, ha⟩ := hu.exists_le_covby
    obtain ⟨b, hvb, hb⟩ := hv.exists_le_covby
    have hxa := hxu.trans hua
    have hxb := hxv.trans hvb
    have hnle : ∀ c : L, x ≤ c → c < x ⊔ j → ¬ j ≤ c :=
      fun c hxc hc hjc => hc.not_ge (sup_le hxc hjc)
    have hnge : ∀ c : L, x ≤ c → ¬ c ≤ j := by
      intro c hxc hcj
      have e : x ⊔ j = j := sup_eq_right.mpr (hxc.trans hcj)
      rcases hj u v bot_le bot_le (huv.trans e) with hh | hh
      · exact hn.1 (hh.trans e.symm)
      · exact hn.2 (hh.trans e.symm)
    have e : (a ⊓ b) ⊔ j = x ⊔ j :=
      le_antisymm (sup_le (inf_le_left.trans ha.lt.le) le_sup_right)
        (sup_le_sup_right (le_inf hxa hxb) j)
    have hjoin : a ⊔ b = x ⊔ j := le_antisymm (sup_le ha.lt.le hb.lt.le)
      (huv ▸ sup_le_sup hua hvb)
    exact h ⟨j, a ⊓ b, a, b, fun hjb => hnle a hxa ha.lt (hjb ▸ bot_le), hj,
      e.symm ▸ ha, e.symm ▸ hb, rfl, hjoin.trans e.symm,
      hnle a hxa ha.lt, hnge a hxa, hnle b hxb hb.lt, hnge b hxb⟩