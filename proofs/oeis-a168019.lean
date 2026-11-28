import OMAStatements.S_oeis_a168019
import Mathlib

namespace OMA.S_oeis_a168019

lemma sum_scale (m : ℕ) (s : Multiset ℕ) : (s.map (m * ·)).sum = m * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, mul_add]

def scale (m t : ℕ) (hm : 0 < m) (q : Nat.Partition t) : Nat.Partition (m * t) where
  parts := q.parts.map (m * ·)
  parts_pos := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    exact Nat.mul_pos hm (q.parts_pos hj)
  parts_sum := by
    rw [sum_scale, q.parts_sum]

def unscale (m t : ℕ) (hm : 0 < m) (p : Nat.Partition (m * t)) (hp : ∀ i ∈ p.parts, m ∣ i) :
    Nat.Partition t where
  parts := p.parts.map (· / m)
  parts_pos := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    exact Nat.div_pos (Nat.le_of_dvd (p.parts_pos hj) (hp j hj)) hm
  parts_sum := by
    have h1 : (p.parts.map (fun i => m * (i / m))) = p.parts := by
      conv_rhs => rw [← Multiset.map_id p.parts]
      refine Multiset.map_congr rfl ?_
      intro i hi
      exact Nat.mul_div_cancel' (hp i hi)
    have h2 : m * (p.parts.map (· / m)).sum = m * t := by
      rw [← sum_scale, Multiset.map_map]
      have : (fun x => m * x) ∘ (fun x => x / m) = fun i => m * (i / m) := rfl
      rw [this, h1, p.parts_sum]
    exact Nat.eq_of_mul_eq_mul_left hm h2

end OMA.S_oeis_a168019

theorem OMA.solution : type_of% @OMA.S_oeis_a168019.main := by
  intro n k
  have hm : 0 < k + 1 := Nat.succ_pos k
  unfold OMA.S_oeis_a168019.A
  split_ifs with hd
  · obtain ⟨t, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hm]
    have hinj : Function.Injective (OMA.S_oeis_a168019.scale (k + 1) t hm) := by
      intro q r h
      have h' := congrArg Nat.Partition.parts h
      simp only [OMA.S_oeis_a168019.scale] at h'
      have : q.parts = r.parts := by
        have := Multiset.map_injective (f := fun x => (k + 1) * x)
          (fun a b hab => Nat.eq_of_mul_eq_mul_left hm hab) h'
        exact this
      exact Nat.Partition.ext this
    have hc := Finset.card_image_of_injective Finset.univ hinj
    rw [Finset.card_univ] at hc
    rw [← hc]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      refine ⟨OMA.S_oeis_a168019.unscale (k + 1) t hm p hp, ?_⟩
      apply Nat.Partition.ext
      simp only [OMA.S_oeis_a168019.scale, OMA.S_oeis_a168019.unscale, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id p.parts]
      refine Multiset.map_congr rfl ?_
      intro i hi
      exact Nat.mul_div_cancel' (hp i hi)
    · rintro ⟨q, rfl⟩ i hi
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hi
      exact Dvd.intro _ rfl
  · apply Finset.card_eq_zero.2
    rw [Finset.filter_eq_empty_iff]
    intro p _ hp
    apply hd
    rw [← p.parts_sum]
    exact Multiset.dvd_sum hp
