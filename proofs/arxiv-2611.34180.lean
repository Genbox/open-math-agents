import OMAStatements.S_arxiv_2611_34180

namespace OMA.S_arxiv_2611_34180

private def ambient {G : Type} [Group G] (A : Subgroup G) :
    SubgroupType A → SubgroupType G :=
  Quotient.map (fun B => B.map A.subtype) fun B C ⟨e⟩ =>
    ⟨(B.equivMapOfInjective A.subtype A.subtype_injective).symm.trans
      (e.trans (C.equivMapOfInjective A.subtype A.subtype_injective))⟩

private theorem ambientInjective {G : Type} [Group G] (A : Subgroup G) :
    Function.Injective (ambient A) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h B =>
    induction y using Quotient.inductionOn with
    | h C =>
      obtain ⟨e⟩ := Quotient.exact h
      exact Quotient.sound ⟨(B.equivMapOfInjective A.subtype A.subtype_injective).trans
        (e.trans (C.equivMapOfInjective A.subtype A.subtype_injective).symm)⟩

private theorem ambientRel {G : Type} [Group G] (A : Subgroup G) (x y : SubgroupType A) :
    embeddable (ambient A x) (ambient A y) ↔ embeddable x y := by
  induction x using Quotient.inductionOn with
  | h B =>
    induction y using Quotient.inductionOn with
    | h C =>
      exact (embedsCongr (B.equivMapOfInjective A.subtype A.subtype_injective)
        (C.equivMapOfInjective A.subtype A.subtype_injective)).symm

private abbrev Below {G : Type} [Group G] (x : SubgroupType G) :=
  {y : SubgroupType G // embeddable y x}

private def belowRel {G : Type} [Group G] {x : SubgroupType G} (a b : Below x) : Prop :=
  embeddable a.val b.val

private def intoBelow {G : Type} [Group G] (A : Subgroup G) (x : SubgroupType A) :
    Below (classOf A) :=
  ⟨ambient A x, by
    induction x using Quotient.inductionOn with
    | h B =>
      exact ⟨B.subtype.comp (B.equivMapOfInjective A.subtype A.subtype_injective).symm.toMonoidHom,
        B.subtype_injective.comp
          (B.equivMapOfInjective A.subtype A.subtype_injective).symm.injective⟩⟩

private noncomputable def intervalIso {G : Type} [Group G] (A : Subgroup G) :
    embeddable (G := A) ≃r belowRel (x := classOf A) where
  toEquiv := Equiv.ofBijective (intoBelow A) <| by
    constructor
    · exact fun _ _ h => ambientInjective A (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      induction x using Quotient.inductionOn with
      | h B =>
        obtain ⟨f, hf⟩ := hx
        refine ⟨classOf f.range, Subtype.ext ?_⟩
        exact Quotient.sound ⟨(f.range.equivMapOfInjective A.subtype A.subtype_injective).symm.trans
          (MonoidHom.ofInjective hf).symm⟩
  map_rel_iff' := ambientRel A _ _

private def restrictIso {G H : Type} [Group G] [Group H]
    (φ : embeddable (G := G) ≃r embeddable (G := H))
    {x : SubgroupType G} {y : SubgroupType H} (h : φ x = y) :
    belowRel (x := x) ≃r belowRel (x := y) where
  toEquiv :=
    { toFun a := ⟨φ a.val, h ▸ φ.map_rel_iff.mpr a.property⟩
      invFun b := ⟨φ.symm b.val, by
        apply φ.map_rel_iff.mp
        simpa only [φ.apply_symm_apply, h] using b.property⟩
      left_inv a := Subtype.ext (φ.symm_apply_apply _)
      right_inv b := Subtype.ext (φ.apply_symm_apply _) }
  map_rel_iff' := φ.map_rel_iff

end OMA.S_arxiv_2611_34180

open OMA.S_arxiv_2611_34180 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34180.main := by
  intro G H _ _ _ _ L M φ h
  exact ⟨(intervalIso L).trans ((restrictIso φ h).trans (intervalIso M).symm)⟩