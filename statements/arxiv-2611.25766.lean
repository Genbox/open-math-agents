import Mathlib

/-!
# Element-order spectra of sections of a finite group

Source: https://arxiv.org/abs/2611.25766, Lemma 3.
Authors: D. V. Lytkina and V. D. Mazurov.

The spectrum of a section lies in that of the subgroup and hence in that
of the ambient group. To establish criticality, it therefore suffices
to exclude the full spectrum for each proper subgroup and each proper
quotient. Quotients of the full group are represented using its top subgroup.
-/

namespace OMA.S_arxiv_2611_25766

def groupSpectrum (G : Type) [Group G] : Set ℕ :=
  Set.range (orderOf : G → ℕ)

def IsCritical (G : Type) [Group G] (Ω : Set ℕ) : Prop :=
  groupSpectrum G = Ω ∧
    ∀ (K : Subgroup G) (L : Subgroup K) [L.Normal],
      (K ≠ ⊤ ∨ L ≠ ⊥) → groupSpectrum (K ⧸ L) ≠ Ω

theorem main : ∀ (G : Type) [Group G] [Finite G],
    (∀ (K : Subgroup G) (L : Subgroup K) [L.Normal],
      groupSpectrum (K ⧸ L) ⊆ groupSpectrum K ∧ groupSpectrum K ⊆ groupSpectrum G) ∧
    ∀ Ω : Set ℕ, groupSpectrum G = Ω →
      (∀ K : Subgroup G, K ≠ ⊤ → groupSpectrum K ≠ Ω) →
      (∀ (L : Subgroup (⊤ : Subgroup G)) [L.Normal],
        L ≠ ⊥ → groupSpectrum ((⊤ : Subgroup G) ⧸ L) ≠ Ω) →
      IsCritical G Ω := by
  sorry

end OMA.S_arxiv_2611_25766