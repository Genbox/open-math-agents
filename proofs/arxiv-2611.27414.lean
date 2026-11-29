import OMAStatements.S_arxiv_2611_27414

open OMA.S_arxiv_2611_27414

private theorem mem_zpowers_subgroup {G : Type} [Group G] (H : Subgroup G) (x y : H) :
    x ∈ Subgroup.zpowers y ↔ (x : G) ∈ Subgroup.zpowers (y : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using congrArg (fun z : H => (z : G)) hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by simpa using hk)⟩

private theorem adj_subgroup {G : Type} [Group G] (H : Subgroup G) (x y : H) :
    differenceAdj x y ↔ differenceAdj (x : G) (y : G) := by
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have hm : K.map H.subtype = Subgroup.zpowers (x : G) ⊔ Subgroup.zpowers (y : G) := by
    simp only [K, Subgroup.map_sup, MonoidHom.map_zpowers]
    rfl
  have hc := (K.equivMapOfInjective H.subtype Subtype.val_injective).isCyclic
  rw [hm] at hc
  unfold differenceAdj
  rw [← mem_zpowers_subgroup H x y, ← mem_zpowers_subgroup H y x]
  exact and_congr_left' hc

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27414.main := by
  intro G _ _ H
  let vertexMap (x : Vertex H) : Vertex G :=
    ⟨x.1.1, by
      obtain ⟨y, hy⟩ := x.2
      exact ⟨y.1, (adj_subgroup H x.1 y).mp hy⟩⟩
  refine ⟨{ toFun := vertexMap, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Vertex G => z.1) h
  · intro x y
    exact (adj_subgroup H x.1 y.1).symm