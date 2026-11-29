import OMAStatements.S_arxiv_2611_28046

open OMA.S_arxiv_2611_28046

private theorem min_left {K X : Type} [Group K] [MulAction K X]
    (C : OrbitRepresentative K X) (D : X → X → ℝ)
    (hD : ∀ (u : K) a b, D (u • a) (u • b) = D a b) :
    Contractive C D ↔ LeftMinimum C D := by
  constructor
  · intro h a y hy
    obtain ⟨u, hu⟩ := C.attainable a
    refine ⟨⟨u, congrArg (fun v => D v y) hu⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    simpa only [C.invariant, C.fixed y hy] using h (v • a) y
  · intro h a b
    obtain ⟨u, hu⟩ := C.attainable b
    calc
      D (C.rep a) (C.rep b) ≤ D (u • a) (C.rep b) :=
        (h a (C.rep b) (C.mem_chamber b)).2 ⟨u, rfl⟩
      _ = D a b := by rw [← hu, hD]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28046.main := by
  intro K X _ _ C D hD
  refine ⟨min_left C D hD, ?_⟩
  let E (a b : X) := D b a
  have hE (u : K) (a b : X) : E (u • a) (u • b) = E a b := hD u b a
  change Contractive C D ↔ LeftMinimum C E
  rw [← min_left C E hE]
  exact ⟨fun h a b => h b a, fun h a b => h b a⟩