import OMAStatements.S_arxiv_2611_27642

open OMA.S_arxiv_2611_27642

private theorem down_count {G : Type} [Group G] [Finite G] {x y : G}
    (h : down x y) :
    ArithmeticFunction.cardFactors (orderOf x) =
      ArithmeticFunction.cardFactors (orderOf y) + 1 := by
  let X := Subgroup.zpowers x
  let Y := Subgroup.zpowers y
  let T := Y.subgroupOf X
  have hi : T.index.Prime := h.2
  have hc : Nat.card T = Nat.card Y :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.1.le).toEquiv
  have hx : T.index * orderOf y = orderOf x := by
    simpa only [hc, Nat.card_zpowers, X, Y] using T.index_mul_card
  rw [← hx, ArithmeticFunction.cardFactors_mul hi.ne_zero (orderOf_pos y).ne',
    ArithmeticFunction.cardFactors_eq_one_iff_prime.2 hi]
  omega

private theorem flips {G : Type} [Group G] [Finite G] {x y : G} (h : (graph G).Adj x y) :
    ArithmeticFunction.cardFactors (orderOf x) % 2 ≠
      ArithmeticFunction.cardFactors (orderOf y) % 2 := by
  change down x y ∨ down y x at h
  rcases h with h | h <;> have := down_count h <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27642.main := by
  intro G _ _
  constructor
  · constructor
    · rw [Set.disjoint_left]
      intro x hx hy
      change ArithmeticFunction.cardFactors (orderOf x) % 2 = 0 at hx
      change ArithmeticFunction.cardFactors (orderOf x) % 2 = 1 at hy
      omega
    · intro x y h
      have hne := flips h
      change (_ % 2 = 0 ∧ _ % 2 = 1) ∨ (_ % 2 = 1 ∧ _ % 2 = 0)
      omega
  · classical
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.1 hs
    have h₁ := flips hxy
    have h₂ := flips hxz
    have h₃ := flips hyz
    omega