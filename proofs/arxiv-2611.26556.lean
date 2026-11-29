import OMAStatements.S_arxiv_2611_26556

open OMA.S_arxiv_2611_26556 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26556.main := by
  intro V _ _ G _ d hn hd hcut
  have small (A : Finset V) (hne : A.Nonempty)
      (hproper : A.card < Fintype.card V) (hs : A.card ≤ d)
      (hin : ∀ v ∈ A, G.degree v ≤ d + (G.neighborFinset v ∩ A).card) : False := by
    apply hcut
    refine ⟨A, hne, ?_, ?_, ?_⟩
    · intro h
      simp [h] at hproper
    · intro v hv
      have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset v) A
      rw [G.card_neighborFinset_eq_degree] at hsum
      have := hin v hv
      omega
    · intro v _
      exact (Finset.card_le_card Finset.inter_subset_right).trans hs
  have hdeg (v : V) : d + 1 ≤ G.degree v := by
    by_contra! h
    refine small {v} (by simp) (by simpa using show 1 < Fintype.card V by omega)
      (by simpa using show 1 ≤ d by omega) ?_
    intro w hw
    obtain rfl : w = v := Finset.mem_singleton.mp hw
    omega
  have proper (v : V) : d + 1 < Fintype.card V :=
    (hdeg v).trans_lt (G.degree_lt_card_verts v)
  have near (A : Finset V) {u v : V} (hv : v ∈ A) (h : G.Adj u v) :
      v ∈ G.neighborFinset u ∩ A :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr h, hv⟩
  have indep (u v : V) (hu : G.degree u = d + 1) (hv : G.degree v = d + 1) :
      ¬ G.Adj u v := by
    intro h
    have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair h.ne
    refine small {u, v} (by simp) (by rw [hcard]; have := proper u; omega)
      (by omega) ?_
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hwu | hwv
    · subst w
      rw [hu]
      have hpos := Finset.card_pos.mpr ⟨v, near {u, v} (by simp) h⟩
      omega
    · subst w
      rw [hv]
      have hpos := Finset.card_pos.mpr ⟨u, near {u, v} (by simp) h.symm⟩
      omega
  refine ⟨hdeg, indep, ?_⟩
  intro v hv
  rw [Finset.card_le_one_iff]
  intro x y hx hy
  by_contra hxy
  simp only [Finset.mem_filter, G.mem_neighborFinset] at hx hy
  let A : Finset V := {v, x, y}
  have hcard : A.card = 3 := by
    change (insert v ({x, y} : Finset V)).card = 3
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp [hx.1.ne, hy.1.ne]
  refine small A ⟨v, by simp [A]⟩ (by rw [hcard]; have := proper v; omega)
    (by omega) ?_
  intro w hw
  simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with hw | hw | hw
  · subst w
    rw [hv]
    have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset v ∩ A := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha
      · subst a
        exact near A (by simp [A]) hx.1
      · subst a
        exact near A (by simp [A]) hy.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hxy] at hle
    omega
  · subst w
    rw [hx.2]
    have hpos := Finset.card_pos.mpr ⟨v, near A (by simp [A]) hx.1.symm⟩
    omega
  · subst w
    rw [hy.2]
    have hpos := Finset.card_pos.mpr ⟨v, near A (by simp [A]) hy.1.symm⟩
    omega