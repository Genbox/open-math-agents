import OMAStatements.S_mo_12620
import Mathlib

open SimpleGraph
open OMA.S_mo_12620

theorem OMA.solution : type_of% @OMA.S_mo_12620.main := by
  intro G _ S _hfin hcl n hn
  have adj : ∀ (φ : G ≃* G), (∀ g, φ g ∈ S ↔ g ∈ S) → ∀ x y,
      (SimpleGraph.mulCayley S).Adj x y → (SimpleGraph.mulCayley S).Adj (φ x) (φ y) := by
    intro φ hφ x y h
    rw [SimpleGraph.mulCayley_adj'] at h ⊢
    obtain ⟨hne, g, hg, h⟩ := h
    refine ⟨φ.injective.ne hne, φ g, (hφ g).2 hg, ?_⟩
    rcases h with h | h
    · left; rw [← map_mul, h]
    · right; rw [← map_mul, ← h]
  have le : ∀ (f : G → G), (∀ x y, (SimpleGraph.mulCayley S).Adj x y →
      (SimpleGraph.mulCayley S).Adj (f x) (f y)) → ∀ x y,
      (SimpleGraph.mulCayley S).edist (f x) (f y) ≤ (SimpleGraph.mulCayley S).edist x y := by
    intro f hf x y
    by_cases hr : (SimpleGraph.mulCayley S).Reachable x y
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
      let hom : (SimpleGraph.mulCayley S) →g (SimpleGraph.mulCayley S) := ⟨f, fun {a b} h => hf a b h⟩
      have := (p.map hom).edist_le
      rw [Walk.length_map, hp] at this
      exact this
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]; exact le_top
  have hsymm : ∀ (φ : G ≃* G), (∀ g, φ g ∈ S ↔ g ∈ S) → ∀ g, φ.symm g ∈ S ↔ g ∈ S := by
    intro φ hφ g
    rw [← hφ (φ.symm g)]; simp
  have dist : ∀ (φ : G ≃* G), (∀ g, φ g ∈ S ↔ g ∈ S) → ∀ x y,
      (SimpleGraph.mulCayley S).edist (φ x) (φ y) = (SimpleGraph.mulCayley S).edist x y := by
    intro φ hφ x y
    apply le_antisymm (le φ (adj φ hφ) x y)
    have := le φ.symm (adj φ.symm (hsymm φ hφ)) (φ x) (φ y)
    simpa using this
  have mem : ∀ (φ : G ≃* G), (∀ g, φ g ∈ S ↔ g ∈ S) → ∀ x : CayleyBall S n,
      (SimpleGraph.mulCayley S).edist 1 (φ x.val) ≤ n := by
    intro φ hφ x
    have := dist φ hφ 1 x.val
    rw [map_one] at this
    rw [this]; exact x.2
  let perm : ∀ (φ : G ≃* G), (∀ g, φ g ∈ S ↔ g ∈ S) → Equiv.Perm (CayleyBall S n) := fun φ hφ =>
    { toFun := fun x => ⟨φ x.val, mem φ hφ x⟩
      invFun := fun x => ⟨φ.symm x.val, mem φ.symm (hsymm φ hφ) x⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  have Sball : ∀ s ∈ S, (SimpleGraph.mulCayley S).edist 1 s ≤ n := by
    intro s hs
    by_cases h1 : (1 : G) = s
    · rw [h1, SimpleGraph.edist_self]; simp
    · have hadj : (SimpleGraph.mulCayley S).Adj 1 s := by
        rw [SimpleGraph.mulCayley_adj']
        exact ⟨h1, s, hs, Or.inl (one_mul s)⟩
      have h2 := (SimpleGraph.edist_eq_one_iff_adj).2 hadj
      rw [h2]; exact_mod_cast hn
  refine ⟨⟨fun φ => perm φ.1 φ.2, ?_⟩, ?_⟩
  · intro φ ψ h
    apply Subtype.ext
    apply MulEquiv.ext
    have : ∀ x, φ.1 x = ψ.1 x := by
      have key : Set.EqOn (φ.1 : G →* G) (ψ.1 : G →* G) (Subgroup.closure S) := by
        apply MonoidHom.eqOn_closure
        intro s hs
        have := congrArg (fun p => (p ⟨s, Sball s hs⟩).val) h
        exact this
      intro x
      exact key (by rw [hcl]; trivial)
    exact this
  · intro φ
    refine ⟨fun x => rfl, ?_⟩
    intro x y
    exact dist φ.1 φ.2 x.val y.val
