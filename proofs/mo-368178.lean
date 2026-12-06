import OMAStatements.S_mo_368178

open OMA.S_mo_368178

theorem OMA.solution : type_of% @OMA.S_mo_368178.main := by
  intro n G inst
  have hpair (i j : Fin n) :
      (if G.Adj i j ∧ i < j then 1 else 0 : ℕ) +
      (if G.Adj j i ∧ j < i then 1 else 0 : ℕ) =
        (if G.Adj i j then 1 else 0 : ℕ) := by
    by_cases h : G.Adj i j
    · have hs : G.Adj j i := h.symm
      have hne : i ≠ j := G.ne_of_adj h
      rcases lt_or_gt_of_ne hne with hij | hji
      · simp [h, hs, hij, not_lt_of_ge hij.le]
      · simp [h, hs, hji, not_lt_of_ge hji.le]
    · have hs : ¬ G.Adj j i := fun hh => h hh.symm
      simp [h, hs]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ i < j then 1 else 0 : ℕ) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj j i ∧ j < i then 1 else 0 := by
    rw [Finset.sum_comm]
  calc
    2 * (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ i < j then 1 else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ i < j then 1 else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if G.Adj j i ∧ j < i then 1 else 0) := by omega
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ((if G.Adj i j ∧ i < j then 1 else 0) + (if G.Adj j i ∧ j < i then 1 else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then 1 else 0 := by simp only [hpair]