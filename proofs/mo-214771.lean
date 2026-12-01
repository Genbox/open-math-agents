import OMAStatements.S_mo_214771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  dsimp
  have hsub :
      ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image
          (fun ab => Nat.lcm ab.1 ab.2) ⊆
      ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image
          (fun ab => ab.1 * ab.2) := by
    intro x hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    have ha := (Finset.mem_product.mp hab).1
    have hb := (Finset.mem_product.mp hab).2
    have ha1 : 0 < a := by have := (Finset.mem_Icc.mp ha).1; omega
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hdiv : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hqpos : 0 < a / Nat.gcd a b :=
      Nat.div_pos (Nat.le_of_dvd ha1 hdiv) hg
    have hqle : a / Nat.gcd a b ≤ n :=
      (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp ha).2
    have heq : Nat.lcm a b = (a / Nat.gcd a b) * b := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        Nat.gcd a b * Nat.lcm a b = a*b := Nat.gcd_mul_lcm a b
        _ = (a / Nat.gcd a b * Nat.gcd a b) * b := by rw [Nat.div_mul_cancel hdiv]
        _ = Nat.gcd a b * ((a / Nat.gcd a b) * b) := by ac_rfl
    apply Finset.mem_image.mpr
    refine ⟨(a / Nat.gcd a b,b), Finset.mem_product.mpr ⟨?_, hb⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hqpos, hqle⟩
    · exact heq.symm
  constructor
  · exact Finset.card_le_card hsub
  · intro hn
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro hequal
    have hnmem : n*n ∈ ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image
        (fun ab => ab.1 * ab.2) := by
      apply Finset.mem_image.mpr
      exact ⟨(n,n), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩, rfl⟩
    have hlcm := hequal.symm ▸ hnmem
    obtain ⟨⟨a,b⟩, hab, heq⟩ := Finset.mem_image.mp hlcm
    have ha := Finset.mem_Icc.mp (Finset.mem_product.mp hab).1
    have hb := Finset.mem_Icc.mp (Finset.mem_product.mp hab).2
    have hmul : Nat.lcm a b ≤ a*b := by
      apply Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega) : 0 < a*b)
      apply Nat.lcm_dvd
      · exact ⟨b,rfl⟩
      · exact ⟨a,by simp [Nat.mul_comm]⟩
    have heq2 : Nat.lcm a b = n*n := by simpa using heq
    have habbound : n*n ≤ a*b := by omega
    have han : a = n := by
      by_contra h
      have hlt : a < n := by omega
      have h : a*b < n*n := calc
        a*b ≤ a*n := Nat.mul_le_mul_left a hb.2
        _ < n*n := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    have hbn : b = n := by
      by_contra h
      have hlt : b < n := by omega
      have h : a*b < n*n := calc
        a*b ≤ n*b := Nat.mul_le_mul_right b ha.2
        _ < n*n := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    subst a
    subst b
    simp at heq
    nlinarith