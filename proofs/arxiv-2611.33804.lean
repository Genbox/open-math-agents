import OMAStatements.S_arxiv_2611_33804

open scoped BigOperators

namespace OMA.S_arxiv_2611_33804

private theorem incidenceBound {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    (facet : ι → Finset V) (S : Finset V) (R : Finset (V × V))
    (hS : ∀ T, IsTransversal facet T → S.card ≤ T.card)
    (hR : IsRectangleCover facet R) :
    S.card * Fintype.card ι ≤ R.card * Finset.univ.sup (starSize facet) := by
  classical
  let through := fun i => R.filter fun p => p.1 ∈ facet i
  have hcard (i : ι) : S.card ≤ (through i).card := by
    have htrans : IsTransversal facet ((through i).image Prod.snd) := by
      intro j
      obtain ⟨p, hp, hi, hj⟩ := hR i j
      exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hi⟩, rfl⟩, hj⟩
    exact (hS _ htrans).trans Finset.card_image_le
  calc
    S.card * Fintype.card ι = ∑ _i : ι, S.card := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (through i).card := Finset.sum_le_sum fun i _ => hcard i
    _ = ∑ p ∈ R, starSize facet p.1 := by
      calc
        (∑ i, (through i).card) =
            ∑ i : ι, ∑ p ∈ R, (if p.1 ∈ facet i then 1 else 0 : ℕ) :=
          Finset.sum_congr rfl fun i _ => (Finset.sum_boole _ _).symm
        _ = ∑ p ∈ R, ∑ i : ι, (if p.1 ∈ facet i then 1 else 0 : ℕ) :=
          Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_boole _ _
    _ ≤ ∑ _p ∈ R, Finset.univ.sup (starSize facet) :=
      Finset.sum_le_sum fun p _ => Finset.le_sup (Finset.mem_univ p.1)
    _ = R.card * Finset.univ.sup (starSize facet) := by simp

end OMA.S_arxiv_2611_33804

open OMA.S_arxiv_2611_33804 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33804.main := by
  intro V ι _ _ _ _ facet hfacet S R hS hSmin hR hRmin
  classical
  let δ := Finset.univ.sup (starSize facet)
  change (S.card * Fintype.card ι + δ - 1) / δ ≤ R.card ∧ R.card ≤ S.card ^ 2
  constructor
  · obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨v, hv⟩ := hfacet i
    have hstar : 0 < starSize facet v :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hδ : 0 < δ := hstar.trans_le (Finset.le_sup (Finset.mem_univ v))
    have hcount : S.card * Fintype.card ι ≤ R.card * δ :=
      incidenceBound facet S R hSmin hR
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hδ, Nat.succ_mul]
    omega
  · have hprod : IsRectangleCover facet (S ×ˢ S) := by
      intro i j
      obtain ⟨v, hv, hi⟩ := hS i
      obtain ⟨w, hw, hj⟩ := hS j
      exact ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, hi, hj⟩
    simpa [Finset.card_product, pow_two] using hRmin (S ×ˢ S) hprod