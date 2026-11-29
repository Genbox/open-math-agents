import OMAStatements.S_arxiv_2611_32124
import Mathlib

open OMA.S_arxiv_2611_32124

private noncomputable def delta {P R : Type} [Zero R] [One R] (b : P) (x : P) : R := by
  classical
  exact if x = b then 1 else 0

private lemma delta_locallyFinite {P R : Type} [LE P] [Zero R] [One R] (b : P) :
    LocallyFiniteSupport (delta (R := R) b) := by
  classical
  intro a
  refine (Set.finite_singleton b).subset ?_
  intro x hx
  by_contra hn
  have hne : x ≠ b := by simpa using hn
  exact hx.2 (by simp [delta, hne])

open scoped Classical in
private lemma conv_delta {P R : Type} [PartialOrder P] [CommRing R]
    (d : (a : P) → Set.Iic a → P) (f : P → R) (a b : P) :
    conv d (delta b) f a = if hb : b ≤ a then f (d a ⟨b, hb⟩) else 0 := by
  classical
  unfold conv
  split_ifs with hb
  · rw [finsum_eq_single _ ⟨b, hb⟩]
    · simp [delta]
    · intro x hx
      have hne : x.val ≠ b := fun h => hx (Subtype.ext h)
      simp [delta, hne]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro x
    have hne : x.val ≠ b := fun h => hb (h ▸ x.property)
    simp [delta, hne]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32124.main := by
  classical
  intro P R _ _ _ d
  constructor
  · intro h a b
    have he := h (delta (R := R) b.val) (delta (R := R) (d a b))
      (delta_locallyFinite (R := R) b.val) (delta_locallyFinite (R := R) (d a b)) a
    have hb : b.val ≤ a := b.property
    rw [conv_delta, conv_delta, dif_pos hb] at he
    simp only [delta, if_pos rfl] at he
    by_cases hc : d a b ≤ a
    · rw [dif_pos hc] at he
      refine ⟨hc, ?_⟩
      by_contra hn
      rw [if_neg hn] at he
      exact one_ne_zero he
    · rw [dif_neg hc] at he
      exact (one_ne_zero he).elim
  · intro h f g _ _ a
    let e : Set.Iic a ≃ Set.Iic a := {
      toFun := fun b => ⟨d a b, (h a b).choose⟩
      invFun := fun b => ⟨d a b, (h a b).choose⟩
      left_inv := fun b => Subtype.ext (h a b).choose_spec
      right_inv := fun b => Subtype.ext (h a b).choose_spec }
    unfold conv
    calc
      (∑ᶠ b : Set.Iic a, f b * g (d a b)) =
          ∑ᶠ b : Set.Iic a, g (e b) * f (d a (e b)) := by
        apply finsum_congr
        intro b
        change f b * g (d a b) = g (d a b) * f (d a ⟨d a b, (h a b).choose⟩)
        rw [(h a b).choose_spec, mul_comm]
      _ = ∑ᶠ b : Set.Iic a, g b * f (d a b) :=
        finsum_comp_equiv e (f := fun b => g b * f (d a b))