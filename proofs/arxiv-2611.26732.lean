import OMAStatements.S_arxiv_2611_26732

open Subgroup

namespace OMA.S_arxiv_2611_26732

private theorem memCyclicOfOrderDvd {K : Type} [Group K] [Finite K] [IsCyclic K]
    {x y : K} (hd : orderOf x ∣ orderOf y) : x ∈ zpowers y := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let S := Finset.univ.filter fun z : K => z ^ orderOf y = 1
  let T := (zpowers y : Set K).toFinset
  have hT : T.card = orderOf y := by simp [T, Fintype.card_zpowers]
  have hS : S.card ≤ orderOf y := IsCyclic.card_pow_eq_one_le (orderOf_pos y)
  have hsub : T ⊆ S := by
    intro z hz
    have hz' : z ∈ zpowers y := Set.mem_toFinset.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, orderOf_dvd_iff_pow_eq_one.mp
      (orderOf_dvd_of_mem_zpowers hz')⟩
  have hEq := Finset.eq_of_subset_of_card_le hsub (hS.trans_eq hT.symm)
  have hx : x ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, orderOf_dvd_iff_pow_eq_one.mp hd⟩
  have hxT : x ∈ T := hEq.symm ▸ hx
  exact Set.mem_toFinset.mp hxT

private theorem comparePowers {K : Type} [Group K] [Finite K] [IsCyclic K]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p K) (x y : K) :
    x ∈ zpowers y ∨ y ∈ zpowers x := by
  obtain ⟨m, hm⟩ := hp.exists_orderOf_eq_pow x
  obtain ⟨n, hn⟩ := hp.exists_orderOf_eq_pow y
  rcases le_total m n with h | h
  · exact Or.inl (memCyclicOfOrderDvd (hm.symm ▸ hn.symm ▸ pow_dvd_pow p h))
  · exact Or.inr (memCyclicOfOrderDvd (hn.symm ▸ hm.symm ▸ pow_dvd_pow p h))

private theorem liftMembership {G : Type} [Group G] {M : Subgroup G} {x y : M}
    (h : x ∈ zpowers y) : (x : G) ∈ zpowers (y : G) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, by simpa using congrArg Subtype.val hn⟩

end OMA.S_arxiv_2611_26732

open OMA.S_arxiv_2611_26732 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26732.main := by
  intro G _ _ s M p _ _ hs hcyclic hprime huniq
  classical
  let _ : IsCyclic M := hcyclic
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have inside {H : Subgroup G} (hH : IsCyclic H) (hsm : s ∈ H) : H ≤ M := by
    obtain ⟨T, hle, hmax⟩ := Finite.exists_le_maximal
      (p := fun T : Subgroup G => IsCyclic T) hH
    simpa only [huniq T (hle hsm) hmax] using hle
  have heq : omegaSet s = (M : Set G) := by
    ext g
    change (g ∈ zpowers (s * g) ∨ s * g ∈ zpowers g) ↔ g ∈ M
    constructor
    · rintro (hg | hsg)
      · have hs' : s ∈ zpowers (s * g) := by
          simpa [mul_assoc] using (zpowers (s * g)).mul_mem (Subgroup.mem_zpowers _)
            ((zpowers (s * g)).inv_mem hg)
        exact inside (inferInstance : IsCyclic (zpowers (s * g))) hs' hg
      · have hs' : s ∈ zpowers g := by
          simpa [mul_assoc] using (zpowers g).mul_mem hsg
            ((zpowers g).inv_mem (Subgroup.mem_zpowers _))
        exact inside (inferInstance : IsCyclic (zpowers g)) hs' (Subgroup.mem_zpowers _)
    · intro hg
      let x : M := ⟨g, hg⟩
      let y : M := ⟨s * g, M.mul_mem hs hg⟩
      exact (comparePowers hprime x y).imp liftMembership liftMembership
  refine ⟨heq, ?_⟩
  rw [localCount, heq]
  rfl