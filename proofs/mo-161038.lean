import OMAStatements.S_mo_161038
import Mathlib

open Finset

theorem interval_sum161038 {V : Type} [DecidableEq V] (σ ρ : Finset V) (h : ρ ⊆ σ) :
    ∑ τ ∈ σ.powerset.filter (fun τ => ρ ⊆ τ), ((-1 : ℤ) ^ τ.card) =
      if ρ = σ then (-1 : ℤ) ^ σ.card else 0 := by
  have h1 : ∑ τ ∈ σ.powerset.filter (fun τ => ρ ⊆ τ), ((-1 : ℤ) ^ τ.card) =
      ∑ S ∈ (σ \ ρ).powerset, ((-1 : ℤ) ^ (S ∪ ρ).card) := by
    symm
    apply Finset.sum_nbij' (fun S => S ∪ ρ) (fun τ => τ \ ρ)
    · intro S hS
      simp only [mem_powerset, mem_filter] at hS ⊢
      constructor
      · intro x hx
        rcases mem_union.1 hx with hx | hx
        · exact (mem_sdiff.1 (hS hx)).1
        · exact h hx
      · exact subset_union_right
    · intro τ hτ
      simp only [mem_powerset, mem_filter] at hτ ⊢
      intro x hx
      have := mem_sdiff.1 hx
      exact mem_sdiff.2 ⟨hτ.1 this.1, this.2⟩
    · intro S hS
      simp only [mem_powerset] at hS
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hn⟩
        · exact hx
        · exact absurd hx hn
      · intro hx
        exact ⟨Or.inl hx, fun hr => (mem_sdiff.1 (hS hx)).2 hr⟩
    · intro τ hτ
      simp only [mem_powerset, mem_filter] at hτ
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact hτ.2 hx
      · intro hx
        by_cases hr : x ∈ ρ
        · exact Or.inr hr
        · exact Or.inl ⟨hx, hr⟩
    · intro S hS; rfl
  have h2 : ∀ S ∈ (σ \ ρ).powerset, ((-1 : ℤ) ^ (S ∪ ρ).card) = (-1) ^ ρ.card * (-1) ^ S.card := by
    intro S hS
    simp only [mem_powerset] at hS
    have hd : Disjoint S ρ := by
      rw [Finset.disjoint_left]
      intro x hx hr
      exact (mem_sdiff.1 (hS hx)).2 hr
    rw [Finset.card_union_of_disjoint hd, pow_add, mul_comm]
  rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
  by_cases hρ : ρ = σ
  · subst hρ; simp
  · have : σ \ ρ ≠ ∅ := by
      intro he
      apply hρ
      exact Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.1 he)
    simp [hρ, this]

theorem OMA.solution : type_of% @OMA.S_mo_161038.main := by
  classical
  intro V K x
  have key : ∀ σ : K.faces, OMA.S_mo_161038.I K (OMA.S_mo_161038.I K (Finsupp.single σ 1)) = Finsupp.single σ 1 := by
    intro σ
    ext ρ
    simp only [OMA.S_mo_161038.I, Finsupp.linearCombination_single, one_smul, map_sum]
    simp only [Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_subtype, Finset.mem_powerset]
    have hne : ρ.1.Nonempty := (K.isRelLowerSet_faces ρ.2).1
    rw [Finset.sum_subtype_eq_sum_filter (fun τ : Finset V => (-1 : ℤ) ^ (#τ - 1) * if ρ.1 ⊆ τ then (-1 : ℤ) ^ (#ρ.1 - 1) else 0)]
    have h3 : ∑ τ ∈ σ.1.powerset.filter (· ∈ K.faces), (-1 : ℤ) ^ (#τ - 1) * (if ρ.1 ⊆ τ then (-1 : ℤ) ^ (#ρ.1 - 1) else 0)
        = (-1 : ℤ) ^ (#ρ.1 - 1) * ∑ τ ∈ σ.1.powerset.filter (fun τ => ρ.1 ⊆ τ), (-1 : ℤ) ^ (#τ - 1) := by
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [Finset.mem_powerset] at hτ
      by_cases hρτ : ρ.1 ⊆ τ
      · have hτn : τ.Nonempty := hne.mono hρτ
        have hτK : τ ∈ K.faces := (K.isRelLowerSet_faces σ.2).2 hτ hτn
        simp [hρτ, hτK, mul_comm]
      · simp [hρτ]
    have h4 : ∑ τ ∈ σ.1.powerset.filter (fun τ => ρ.1 ⊆ τ), (-1 : ℤ) ^ (#τ - 1)
        = - ∑ τ ∈ σ.1.powerset.filter (fun τ => ρ.1 ⊆ τ), (-1 : ℤ) ^ #τ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro τ hτ
      simp only [Finset.mem_filter] at hτ
      have hτn : τ.Nonempty := hne.mono hτ.2
      have : #τ = (#τ - 1) + 1 := by have := hτn.card_pos; omega
      conv_rhs => rw [this, pow_succ]
      simp
    rw [h3, h4]
    by_cases hs : ρ.1 ⊆ σ.1
    · rw [interval_sum161038 σ.1 ρ.1 hs]
      by_cases hρσ : ρ.1 = σ.1
      · have : σ = ρ := Subtype.ext hρσ.symm
        subst this
        have hc : #σ.1 = (#σ.1 - 1) + 1 := by have := hne.card_pos; omega
        rw [if_pos rfl, if_pos rfl, hc, pow_succ]
        simp [← pow_add, ← two_mul, pow_mul]
      · have : σ ≠ ρ := fun h => hρσ (congrArg Subtype.val h).symm
        simp [hρσ, this]
    · have hempty : σ.1.powerset.filter (fun τ => ρ.1 ⊆ τ) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_powerset] at hτ
        exact hs (hτ.2.trans hτ.1)
      have : σ ≠ ρ := fun h => hs (by rw [h])
      simp [hempty, this]
  have hcomp : (OMA.S_mo_161038.I K).comp (OMA.S_mo_161038.I K) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro σ c
    rw [← Finsupp.smul_single_one, LinearMap.comp_apply, map_smul, map_smul, key]
    simp
  exact LinearMap.congr_fun hcomp x
