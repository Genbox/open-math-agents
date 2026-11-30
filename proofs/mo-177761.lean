import OMAStatements.S_mo_177761
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K instF instT instD f
  let g : K[X] := X^(Fintype.card K)-X
  have hg0 : g ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hd0 : gcd f g ≠ 0 := by
    intro hzero
    have hd := gcd_dvd_right f g
    rw [hzero, zero_dvd_iff] at hd
    exact hg0 hd
  have hgsplit : g.Splits := by
    simpa [g, Nat.card_eq_fintype_card] using (Polynomial.splits_X_pow_nat_card_sub_X (K := K))
  have hsplit : (gcd f g).Splits := hgsplit.of_dvd hg0 (gcd_dvd_right f g)
  change (∃ a : K, f.eval a = 0) ↔ 0 < (gcd f g).natDegree
  constructor
  · rintro ⟨a,ha⟩
    have hfa : (X-C a) ∣ f := dvd_iff_isRoot.mpr ha
    have hga : (X-C a) ∣ g := dvd_iff_isRoot.mpr (by simp [g, FiniteField.pow_card])
    have hd : (X-C a) ∣ gcd f g := dvd_gcd hfa hga
    have hdeg := natDegree_le_of_dvd hd hd0
    have hpos : 1 ≤ (gcd f g).natDegree := by simpa using hdeg
    omega
  · intro hdeg
    have hr : (gcd f g).roots ≠ 0 := hsplit.roots_ne_zero (by omega)
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hr
    have hroot : (gcd f g).IsRoot a := isRoot_of_mem_roots ha
    have hdiv : (X-C a) ∣ gcd f g := dvd_iff_isRoot.mpr hroot
    have hfa : (X-C a) ∣ f := dvd_trans hdiv (gcd_dvd_left f g)
    exact ⟨a,dvd_iff_isRoot.mp hfa⟩