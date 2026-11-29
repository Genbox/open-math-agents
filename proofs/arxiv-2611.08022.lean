import OMAStatements.S_arxiv_2611_08022

open OMA.S_arxiv_2611_08022

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08022.main := by
  intro k hk w hw x y
  have sep : ∀ (A B : TypeVertex k) (i : Fin k), i ∈ A.1 → i ∉ B.1 →
      ∃ z : Blowup k w, Disjoint B.1 z.1.1 ∧ ¬ Disjoint A.1 z.1.1 := by
    intro A B i hi hn
    have hp : ({i} : Finset (Fin k)) ≠ Finset.univ := by
      intro heq
      obtain ⟨j, hj⟩ := B.2.1
      have hj' : j ∈ ({i} : Finset (Fin k)) := by rw [heq]; simp
      have hji : j = i := Finset.mem_singleton.mp hj'
      subst j
      exact hn hj
    let C : TypeVertex k := ⟨{i}, Finset.singleton_nonempty i, hp⟩
    let z : Blowup k w := ⟨C, ⟨0, hw C⟩⟩
    refine ⟨z, ?_, ?_⟩
    · simpa [z, C] using hn
    · simpa [z, C] using hi
  constructor
  · intro h
    apply Subtype.ext
    apply Finset.ext
    intro i
    constructor
    · intro hi
      by_contra hn
      obtain ⟨z, hz, hz'⟩ := sep x.1 y.1 i hi hn
      exact hz' ((h z).mpr hz)
    · intro hi
      by_contra hn
      obtain ⟨z, hz, hz'⟩ := sep y.1 x.1 i hi hn
      exact hz' ((h z).mp hz)
  · intro h z
    simp only [adjacent]
    rw [h]