import OMAStatements.S_mo_133306

theorem OMA.solution : type_of% @OMA.S_mo_133306.main := by
  intro n N hn hN
  let s := (Nat.divisors n).filter (fun d => N ≤ d)
  have hmem (d : ℕ) (hd : d ∈ s) : d ∣ n ∧ 0 < d ∧ N ≤ d := by
    have h := Finset.mem_filter.mp hd
    have hdiv := (Nat.mem_divisors.mp h.1).1
    exact ⟨hdiv, Nat.pos_of_dvd_of_pos hdiv hn, h.2⟩
  have hcard : s.card ≤ (Finset.Icc 1 (n / N)).card := by
    apply Finset.card_le_card_of_injOn (fun d => n / d)
    · intro d hd
      obtain ⟨hdiv, hdpos, hNd⟩ := hmem d hd
      apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd hn hdiv) hdpos
      · exact Nat.div_le_div_left hNd hN
    · intro d hd e he hde
      obtain ⟨hdiv, hdpos, _⟩ := hmem d hd
      obtain ⟨hediv, hepos, _⟩ := hmem e he
      have h1 := Nat.div_div_self hdiv (Nat.ne_of_gt hn)
      have h2 := Nat.div_div_self hediv (Nat.ne_of_gt hn)
      change n / d = n / e at hde
      rw [hde] at h1
      omega
  simpa [s] using hcard