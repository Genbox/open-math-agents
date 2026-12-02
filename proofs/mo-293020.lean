import OMAStatements.S_mo_293020
import Mathlib

open OMA.S_mo_293020

theorem card_ways (k : ℕ) : ∀ (m : ℕ) (s : ℤ),
    Nat.card {x : Fin m → Fin (2 * k) // total x = s} = ways k m s := by
  intro m
  induction m with
  | zero =>
    intro s
    by_cases hs : s = 0
    · subst hs
      haveI : Unique {x : Fin 0 → Fin (2 * k) // total x = 0} :=
        ⟨⟨⟨Fin.elim0, by simp [total]⟩⟩, fun a => Subtype.ext (Subsingleton.elim _ _)⟩
      rw [Nat.card_unique]; simp [ways]
    · haveI : IsEmpty {x : Fin 0 → Fin (2 * k) // total x = s} :=
        ⟨fun a => hs (by have := a.2; simpa [total] using this.symm)⟩
      rw [Nat.card_of_isEmpty]; simp [ways, hs]
  | succ m ih =>
    intro s
    let e : {x : Fin (m + 1) → Fin (2 * k) // total x = s} ≃
        Σ j : Fin (2 * k), {y : Fin m → Fin (2 * k) // total y = s - face j} :=
      { toFun := fun x => ⟨x.1 0, ⟨Fin.tail x.1, by
          have h := x.2
          simp only [total, Fin.sum_univ_succ] at h
          simp only [total, Fin.tail]
          linarith⟩⟩
        invFun := fun p => ⟨Fin.cons p.1 p.2.1, by
          have h := p.2.2
          simp only [total, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h ⊢
          linarith⟩
        left_inv := fun x => by
          apply Subtype.ext
          simp
        right_inv := fun p => by
          rcases p with ⟨j, y, hy⟩
          simp
          exact HEq.rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [ways]
    exact Finset.sum_congr rfl (fun j _ => ih _)

theorem face_abs (k : ℕ) (i : Fin (2 * k)) : |face i| ≤ 2 * (k : ℤ) - 1 := by
  have := i.isLt
  unfold face
  rw [abs_le]
  constructor <;> omega

theorem total_abs (k m : ℕ) (x : Fin m → Fin (2 * k)) : |total x| ≤ (m : ℤ) * (2 * (k : ℤ) - 1) := by
  unfold total
  calc |∑ i, face (x i)| ≤ ∑ i, |face (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (2 * (k : ℤ) - 1) := Finset.sum_le_sum (fun i _ => face_abs k _)
    _ = (m : ℤ) * (2 * (k : ℤ) - 1) := by simp; ring

theorem mass_eq (k m : ℕ) (s : ℤ) : mass k m s = (ways k m s : ℚ) / (2 * (k : ℚ)) ^ m := by
  unfold mass
  rw [card_ways]

theorem mass_zero (k m : ℕ) (s : ℤ) (h : (m : ℤ) * (2 * (k : ℤ) - 1) < |s|) : mass k m s = 0 := by
  unfold mass
  have : IsEmpty {x : Fin m → Fin (2 * k) // total x = s} :=
    ⟨fun a => by have := total_abs k m a.1; rw [a.2] at this; omega⟩
  rw [Nat.card_of_isEmpty]; simp

theorem OMA.solution : type_of% @OMA.S_mo_293020.main := by
  refine ⟨card_ways, ?_⟩
  intro n m k hk B
  have hB1 : (n : ℤ) ≤ B := le_max_left _ _
  have hB2 : (m : ℤ) * (2 * (k : ℤ) - 1) ≤ B := le_max_right _ _
  rw [tsum_eq_sum (s := Finset.Icc (-B) B)]
  · apply Finset.sum_congr rfl
    intro s _
    rw [mass_eq, mass_eq]
    simp
  · intro s hs
    have hs' : B < |s| := by
      rw [Finset.mem_Icc] at hs
      rw [lt_abs]
      omega
    rw [mass_zero 1 n s (by simp; omega), mass_zero k m s (by omega)]
    simp
