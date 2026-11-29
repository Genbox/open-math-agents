import OMAStatements.S_arxiv_2611_24189
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_24189

private theorem le_high {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (v : V) :
    f v ≤ high f := Finset.le_sup' f (Finset.mem_univ v)

private theorem low_le {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (v : V) :
    low f ≤ f v := Finset.inf'_le f (Finset.mem_univ v)

private theorem high_cases {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) :
    ∃ v, high f = f v := by
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨v,hv⟩

private theorem low_cases {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) :
    ∃ v, low f = f v := by
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨v,hv⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_24189.main := by
  intro V _ _ _ hn c hc0 hc1 hc
  constructor
  · intro f
    let g (v : V) := |f v|
    let S : ℝ := ∑ v, g v
    obtain ⟨a,ha⟩ := high_cases g
    obtain ⟨b,hb⟩ := low_cases g
    have hdiff : variation g ≤ variation f := by
      rw [variation, ha, hb]
      have h := abs_sub_abs_le_abs_sub (f a) (f b)
      have hz : |f a - f b| ≤ variation f := by
        apply abs_le.mpr
        constructor <;> unfold variation <;>
          linarith [le_high f a, le_high f b, low_le f a, low_le f b]
      exact h.trans hz
    have hsum : high g + ((Fintype.card V : ℝ)-1)*low g ≤ S := by
      let A := (Finset.univ : Finset V).erase a
      have hA : A.card = Fintype.card V - 1 :=
        Finset.card_erase_of_mem (Finset.mem_univ _)
      have he : (∑ v ∈ A, g v) + g a = S :=
        Finset.sum_erase_add _ _ (Finset.mem_univ _)
      have h1 := Finset.sum_le_sum (s := A) (fun v _ => low_le g v)
      rw [Finset.sum_const, hA, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
        Nat.cast_one] at h1
      linarith
    have hle : high g - c*S ≤ (1-c)*variation g := by
      have hh := mul_le_mul_of_nonneg_left hsum hc0
      have hl0 : 0 ≤ low g := hb.symm ▸ abs_nonneg _
      have hterm : 0 ≤ ((Fintype.card V : ℝ)*c-1)*low g :=
        mul_nonneg (sub_nonneg.mpr hc) hl0
      unfold variation
      nlinarith
    obtain ⟨r,hr⟩ := high_cases (maximal c f)
    obtain ⟨s,hs⟩ := low_cases (maximal c f)
    have hu : high (maximal c f) ≤ max (high g) (c*S) := by
      rw [hr]
      exact max_le_max (le_high g r) le_rfl
    have hd : c*S ≤ low (maximal c f) := by
      rw [hs]
      exact le_max_right _ _
    have hv0 : 0 ≤ (1-c)*variation g :=
      mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr (hb ▸ le_high g b))
    have hmax : max (high g) (c*S) - c*S ≤ (1-c)*variation g := by
      rw [← max_sub_sub_right, sub_self]
      exact max_le hle hv0
    have hh : variation (maximal c f) ≤ (1-c)*variation g :=
      (sub_le_sub hu hd).trans hmax
    exact hh.trans (mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hc1))
  · intro v
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w,hw⟩ := exists_ne v
    let p := pointMass v
    have hpv : p v = 1 := by simp [p, pointMass]
    have hpw : p w = 0 := by simp [p, pointMass, hw]
    have hp0 (u : V) : 0 ≤ p u := by by_cases h : u = v <;> simp [p, pointMass,h]
    have hp1 (u : V) : p u ≤ 1 := by by_cases h : u = v <;> simp [p, pointMass,h]
    have hsum : (∑ u, |p u|) = 1 := by
      have habs (u : V) : |p u| = p u := abs_of_nonneg (hp0 u)
      simp only [habs]
      simp [p, pointMass]
    have hv1 : high p = 1 := by
      obtain ⟨u,hu⟩ := high_cases p
      exact le_antisymm (hu ▸ hp1 u) (hpv ▸ le_high p v)
    have hv0 : low p = 0 := by
      obtain ⟨u,hu⟩ := low_cases p
      exact le_antisymm (hpw ▸ low_le p w) (hu ▸ hp0 u)
    have hm (u : V) : maximal c p u = max (p u) c := by
      simp [maximal, hsum, abs_of_nonneg (hp0 u)]
    have hm1 : high (maximal c p) = 1 := by
      obtain ⟨u,hu⟩ := high_cases (maximal c p)
      rw [hm] at hu
      apply le_antisymm (hu ▸ max_le (hp1 u) hc1)
      simpa [hm, hpv, max_eq_left hc1] using le_high (maximal c p) v
    have hm0 : low (maximal c p) = c := by
      obtain ⟨u,hu⟩ := low_cases (maximal c p)
      rw [hm] at hu
      apply le_antisymm _ (hu ▸ le_max_right _ _)
      simpa [hm, hpw, max_eq_right hc0] using low_le (maximal c p) w
    simp [variation, hv1,hv0,hm1,hm0,p]