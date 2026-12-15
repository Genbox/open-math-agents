import OMAReductions.R_PartitionParity_subbarao_even_R1_H1_R1

/-!
# An integral-weight route to the progression sieve for partition parity

Credit: @Genbox

Use the weight-zero quotient eta(24z)/eta(48z), whose expansion is
X^(-1) P(X^48)/P(X^24) for the partition series P. Multiplication by
a large power of Delta(24tz) should clear the cusp poles. This leaves
one unsieved eta-quotient construction and an independent projection
lemma for cusp forms. We prove the mod-two cancellation and the
coefficient extraction, including the shift by one, in this file.
-/

namespace OMA.R_PartitionParity_subbarao_even_R1_H1_R1_H4_R1
open PowerSeries
open Finset.HasAntidiagonal
open scoped Classical

private lemma filter_mul (u v : PowerSeries (ZMod 2)) (d a : ℕ)
    (hv : ∀ i, ¬ d ∣ i → coeff i v = 0) (n : ℕ) :
    coeff n ((mk fun i => if i%d = a then coeff i u else 0)*v) =
      if n%d = a then coeff n (u*v) else 0 := by
  rw [coeff_mul, coeff_mul]
  split <;> rename_i h
  · apply Finset.sum_congr rfl
    intro x hx
    rw [coeff_mk]
    by_cases hd : d ∣ x.2
    · have he : x.1 % d = a := by
        rwa [← mem_antidiagonal.mp hx, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero,
          Nat.mod_mod] at h
      rw [if_pos he]
    · rw [hv _ hd, mul_zero, mul_zero]
  · apply Finset.sum_eq_zero
    intro x hx
    rw [coeff_mk]
    by_cases hd : d ∣ x.2
    · have he : x.1 % d ≠ a := by
        rwa [← mem_antidiagonal.mp hx, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero,
          Nat.mod_mod] at h
      rw [if_neg he, zero_mul]
    · rw [hv _ hd, mul_zero]

private lemma square_expand (u : PowerSeries (ZMod 2)) :
    expand 2 (by decide) u = u^2 := by
  ext n
  rw [coeff_expand, pow_two, coeff_mul]
  let S := (antidiagonal n : Finset (ℕ × ℕ))
  let f := fun x : ℕ × ℕ => coeff x.1 u * coeff x.2 u
  have off : ∑ x ∈ S.filter (fun x => x.1 ≠ x.2), f x = 0 := by
    refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _
      have h : (2 : ZMod 2) = 0 := by decide
      change coeff x.1 u * coeff x.2 u + coeff x.2 u * coeff x.1 u = 0
      rw [mul_comm (coeff x.2 u), ← two_mul, h, zero_mul]
    · intro x hx _ he
      exact (Finset.mem_filter.mp hx).2 (congrArg Prod.snd he)
    · intro x hx
      simp only [S, Finset.mem_filter, mem_antidiagonal] at hx ⊢
      exact ⟨(add_comm _ _).trans hx.1, Ne.symm hx.2⟩
  have h := Finset.sum_filter_add_sum_filter_not S (fun x => x.1 = x.2) f
  rw [off, add_zero] at h
  change _ = ∑ x ∈ S, f x
  rw [← h]
  split
  · rename_i hn
    have e : S.filter (fun x => x.1 = x.2) = {(n/2,n/2)} := by
      ext ⟨i,j⟩
      simp only [S, Finset.mem_filter, mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [e, Finset.sum_singleton]
    exact (by simpa only [pow_two] using (ZMod.pow_card (coeff (n/2) u)).symm)
  · rename_i hn
    have e : S.filter (fun x => x.1 = x.2) = ∅ := by
      ext ⟨i,j⟩
      simp only [S, Finset.mem_filter, mem_antidiagonal, Finset.notMem_empty, iff_false]
      omega
    rw [e, Finset.sum_empty]

private lemma extract (r t : ℕ) (u : ℕ → ZMod 2) :
    (mk fun m => if m % (24*t) = 24*r then u (r+t*(m/(24*t))) else 0) =
    (mk fun m => if m % (24*t) = 24*r then
      coeff m (expand 24 (by decide) (mk u)) else 0) := by
  ext m
  rw [coeff_mk, coeff_mk, coeff_expand, coeff_mk]
  by_cases h : m % (24*t) = 24*r
  · have e := Nat.mod_add_div m (24*t)
    rw [h, mul_assoc, ← mul_add] at e
    have d : 24 ∣ m := ⟨_, e.symm⟩
    rw [if_pos d, Nat.div_eq_of_eq_mul_right (by decide : 0 < 24) e.symm]
  · rw [if_neg h, if_neg h]

/-- Unsieved eta quotient after clearing the denominator in its expansion. -/
def H1 : Prop :=
  let P : PowerSeries (ZMod 2) := mk fun m => (Nat.partitionNumber m : ZMod 2)
  let pent : PowerSeries (ZMod 2) := mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta := X * pent ^ 24
  ∀ (t : ℕ) (ht : 0 < t),
    ∃ (K L : ℕ) (k : ℤ)
      (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
      (b : ℕ → ℤ),
      0 < L ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) ∧
      X * (mk fun m => (b m : ZMod 2)) * expand 24 (by decide) P =
        expand 48 (by decide) P * (expand (24*t) (by positivity) delta) ^ (2^K)

/-- Project integral Fourier coefficients to a progression, allowing a higher level. -/
def H2 : Prop :=
  ∀ (L : ℕ) (k : ℤ)
    (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
    (b : ℕ → ℤ), 0 < L →
    (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) →
    ∀ d a : ℕ, 0 < d → a < d →
    ∃ (J : ℕ)
      (G : CuspForm (↑(CongruenceSubgroup.Gamma1 J) : Subgroup (GL (Fin 2) ℝ)) k),
      0 < J ∧ ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 G).coeff m =
        if (m+1)%d = a then (b m : ℂ) else 0

theorem main : H1 → H2 → OMA.R_PartitionParity_subbarao_even_R1_H1_R1.H4 := by
  intro eta sieve
  let P : PowerSeries (ZMod 2) := mk fun m => (Nat.partitionNumber m : ZMod 2)
  let E := expand 24 (by decide) P
  let pent : PowerSeries (ZMod 2) := mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta := X * pent ^ 24
  intro r t ht hr
  obtain ⟨K,L,k,F,b,hL,hF,h⟩ := eta t ht
  obtain ⟨J,G,hJ,hG⟩ := sieve L k F b hL hF (24*t) (24*r) (by positivity) (by omega)
  refine ⟨K,J,k,G,(fun m => if (m+1)%(24*t) = 24*r then b m else 0),hJ,?_,?_⟩
  · intro m
    rw [hG]
    by_cases hm : (m+1)%(24*t) = 24*r <;> simp [hm]
  let V := (expand (24*t) (by positivity) delta) ^ (2^K)
  let B : PowerSeries (ZMod 2) := mk fun m => (b m : ZMod 2)
  have he : E ≠ 0 := by
    intro hz
    have hh := congrArg (coeff 0) hz
    simp only [E, P, coeff_expand, dvd_zero, if_true, Nat.zero_div, coeff_mk,
      Nat.partitionNumber_zero, Nat.cast_one, map_zero] at hh
    exact one_ne_zero hh
  have eq : X * B = E * V := by
    apply mul_right_cancel₀ he
    change X * B * E = expand 48 (by decide) P * V at h
    have sq : expand 48 (by decide) P = E^2 := by
      rw [← square_expand]
      exact expand_mul 2 (by decide) 24 (by decide) P
    rw [h, sq]
    ring
  have hv : ∀ i, ¬ 24*t ∣ i → coeff i V = 0 := by
    intro i hi
    unfold V
    rw [← map_pow, coeff_expand, if_neg hi]
  have expd : (mk fun m => if 24*t ∣ m then coeff (m/(24*t)) delta else 0) =
      expand (24*t) (by positivity) delta := by
    ext m
    rw [coeff_mk, coeff_expand]
  rintro (_|m) hm
  · omega
  change ((if (m+1)%(24*t) = 24*r then b m else 0 : ℤ) : ZMod 2) =
    coeff (m+1) ((mk fun i => if i%(24*t) = 24*r then
      (Nat.partitionNumber (r+t*(i/(24*t))) : ZMod 2) else 0) *
        (mk fun i => if 24*t ∣ i then coeff (i/(24*t)) delta else 0) ^ (2^K))
  rw [extract r t (fun i => (Nat.partitionNumber i : ZMod 2)), expd,
    filter_mul E V (24*t) (24*r) hv, ← eq, coeff_succ_X_mul, coeff_mk]
  by_cases hh : (m+1)%(24*t) = 24*r <;> simp [hh]

end OMA.R_PartitionParity_subbarao_even_R1_H1_R1_H4_R1
