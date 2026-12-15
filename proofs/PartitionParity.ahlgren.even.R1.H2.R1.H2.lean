import OMAReductions.R_PartitionParity_ahlgren_even_R1_H2_R1

/-
# An integral cusp form for partition parity in arithmetic progressions

Credit: @Genbox

Clear the poles of eta(3z)^8 / eta(6z)^8 with a power of Delta(24tz).
Its coefficients are integral by Euler's product. In characteristic two
the eighth powers replace 3 and 6 by 24 and 48. A finite Fourier sum
then selects the desired progression with the shift from the eta quotient.
-/
namespace PartitionSieve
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

end PartitionSieve

noncomputable section
open Function Complex Matrix Matrix.SpecialLinearGroup ModularForm ModularGroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real ModularForm
namespace EtaEight

def f (z : ℍ) : ℂ := ModularForm.eta z ^ 8
def zeta := Complex.exp (2 * π * I / 3)
def chi (a b c d : ZMod 3) : ZMod 3 := if c = 0 then a*b else (a+d)*c
def code (A : SL(2, ℤ)) := chi (A 0 0) (A 0 1) (A 1 0) (A 1 1)
def phase (A : SL(2, ℤ)) := zeta ^ (code A).val

private lemma finite_chars : ∀ a b c d : ZMod 3, a*d - b*c = 1 →
    chi b (-a) d (-c) = chi a b c d ∧
    chi a (a+b) c (c+d) = chi a b c d + 1 := by
  decide +kernel

lemma right (A : SL(2, ℤ)) :
    code (A*S) = code A ∧ code (A*T) = code A + 1 := by
  have hh := A.property
  rw [det_fin_two] at hh
  have he := congrArg (Int.castRingHom (ZMod 3)) hh
  simp only [map_sub,map_mul,map_one,Int.coe_castRingHom] at he
  have mul (B : SL(2, ℤ)) (i j : Fin 2) :
      (A*B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
    change (A.val * B.val) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [code,mul]
  simpa [S,T] using finite_chars _ _ _ _ he

lemma slashS : f ∣[(4:ℤ)] S = f := by
  ext z
  have he : ModularForm.eta (-(↑z)⁻¹) = (sqrt I)⁻¹ * (sqrt z * ModularForm.eta z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.2
  rw [SL_slash_apply, modular_S_smul]
  have hs (x : ℂ) (hx : x ≠ 0) : sqrt x ^ 8 = x ^ 4 := by
    rw [sqrt_eq_exp hx, ← Complex.exp_nat_mul, show (8 : ℕ) * (log x / 2) =
      (4 : ℕ) * log x by push_cast; ring, Complex.exp_nat_mul, exp_log hx]
  simp [f, he, mul_pow, inv_pow, hs _ I_ne_zero, hs _ z.ne_zero, I_pow_four]
  field_simp [z.ne_zero]

lemma slashT : f ∣[(4:ℤ)] T = zeta • f := by
  ext z
  rw [SL_slash_apply,modular_T_smul]
  have hq : Periodic.qParam 1 ((z:ℂ)+1) = Periodic.qParam 1 z := by
    simp [Periodic.qParam, mul_add]
    exact exp_periodic _
  have h8 : Periodic.qParam 24 ((z:ℂ)+1)^8 = zeta * Periodic.qParam 24 z^8 := by
    simp only [Periodic.qParam,zeta,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ht : denom T (z:ℂ) = 1 := by
    change (((T 1 0 : ℤ) : ℝ) : ℂ) * z + (((T 1 1 : ℤ) : ℝ) : ℂ) = 1
    simp [T]
  rw [ht]
  simp [f, ModularForm.eta, eta_q, add_comm (1:ℂ) (z:ℂ), hq, mul_pow, h8, mul_assoc]

lemma phase_T (A : SL(2, ℤ)) : phase (A*T) = phase A * zeta := by
  have hr : IsPrimitiveRoot zeta 3 := by
    simpa [zeta] using Complex.isPrimitiveRoot_exp 3 (by decide)
  unfold phase
  rw [(right A).2, ZMod.val_add, ZMod.val_one, ← pow_succ]
  have h := pow_mod_orderOf zeta ((code A).val+1)
  rw [← hr.eq_orderOf] at h
  exact h

lemma slash_phase (g : SL(2, ℤ)) : f ∣[(4:ℤ)] g = phase g • f := by
  have mem : g ∈ Subgroup.closure ({S,T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  have eq : ∀ A : SL(2, ℤ), (phase A • f) ∣[(4:ℤ)] g = phase (A*g) • f := by
    induction mem using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · intro A
        rw [SL_smul_slash, slashS, show phase (A*S) = phase A by simp only [phase,(right A).1]]
      · intro A
        rw [SL_smul_slash, slashT, smul_smul, phase_T]
    | one => intro A; simp
    | mul x y _ _ hx hy =>
      intro A
      rw [SlashAction.slash_mul, hx, hy, mul_assoc]
    | inv x _ hx =>
      intro A
      have hh := hx (A*x⁻¹)
      rw [inv_mul_cancel_right] at hh
      rw [← hh, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  have e : phase 1 = 1 := by
    have hc : code 1 = 0 := by decide
    simp [phase,hc]
  simpa only [e, one_smul, one_mul] using eq 1

def dilate (n : ℕ) (hn : 0 < n) (z : ℍ) : ℍ :=
  ⟨(n:ℂ)*z, by simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]; exact mul_pos (by positivity) z.im_pos⟩

lemma scaled (n : ℕ) (hn : 0 < n) (h3 : 3 ∣ n)
    (A : SL(2, ℤ)) (hc : (3:ℤ)*n ∣ A 1 0) (z : ℍ) :
    f (dilate n hn (A • z)) = f (dilate n hn z) * (denom A z)^4 := by
  obtain ⟨c,hc⟩ := hc
  let B : SL(2, ℤ) := ⟨!![A 0 0, (n:ℤ)*A 0 1; 3*c, A 1 1], by
    have hh := A.property
    rw [Matrix.det_fin_two, hc] at hh
    simp [Matrix.det_fin_two]
    linear_combination hh⟩
  have hn3 : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h3
  have hB : phase B = 1 := by
    have h : (3 : ZMod 3) = 0 := by decide
    simp [phase,code,chi,B,h,hn3]
  have hact : B • dilate n hn z = dilate n hn (A • z) := by
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply]
    change _ = (n:ℂ) * ↑(A • z)
    rw [coe_specialLinearGroup_apply]
    simp [B,dilate,hc, mul_div_assoc']
    ring
  have he : denom B (dilate n hn z) = denom A z := by
    change (((B 1 0 : ℤ) : ℝ) : ℂ) * ((n:ℂ) * z) + (((B 1 1 : ℤ) : ℝ) : ℂ) =
      (((A 1 0 : ℤ) : ℝ) : ℂ) * z + (((A 1 1 : ℤ) : ℝ) : ℂ)
    simp [B,hc]
    ring
  have h := congrFun (slash_phase B) (dilate n hn z)
  rw [hB,one_smul,SL_slash_apply,hact,he,_root_.zpow_neg,_root_.zpow_ofNat] at h
  exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (denom_ne_zero _ z))).mp h

def quotient (z : ℍ) := f (dilate 3 (by decide) z) / f (dilate 6 (by decide) z)

theorem invariant (A : SL(2, ℤ)) (hc : (18:ℤ) ∣ A 1 0) (z : ℍ) :
    quotient (A • z) = quotient z := by
  unfold quotient
  rw [scaled 3 _ (by decide) A (dvd_trans (by decide) hc),
      scaled 6 _ (by decide) A (dvd_trans (by decide) hc)]
  exact mul_div_mul_right _ _ (pow_ne_zero _ (denom_ne_zero _ z))

theorem invariant_gamma (A : SL(2, ℤ)) (h : A ∈ CongruenceSubgroup.Gamma0 18) (z : ℍ) :
    quotient (A • z) = quotient z := by
  have h0 := CongruenceSubgroup.Gamma0_mem.mp h
  exact invariant A ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0) z

def candidate (t : ℕ) (ht : 0 < t) (N : ℕ) (z : ℍ) : ℂ :=
  quotient z * (f (dilate (24*t) (by positivity) z))^(3*N)

theorem candidate_eq (t : ℕ) (ht : 0 < t) (N : ℕ) (z : ℍ) :
    candidate t ht N z =
      quotient z * (ModularForm.discriminant (dilate (24*t) (by positivity) z))^N := by
  unfold candidate f ModularForm.discriminant
  rw [← pow_mul, ← pow_mul, show 8*(3*N) = 24*N by omega]

theorem candidate_slash (t : ℕ) (ht : 0 < t) (N : ℕ)
    (A : SL(2, ℤ)) (ha : A ∈ CongruenceSubgroup.Gamma1 (72*t)) :
    candidate t ht N ∣[(↑(12*N) : ℤ)] A = candidate t ht N := by
  have hh := ((CongruenceSubgroup.Gamma1_mem _ _).mp ha).2.2
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  have h3 : (3:ℤ)*↑(24*t : ℕ) ∣ A 1 0 := by
    convert hd using 1
    push_cast
    ring
  have h18 : (18:ℤ) ∣ A 1 0 := dvd_trans (by push_cast; exact dvd_mul_of_dvd_left (by decide) _) hd
  funext z
  rw [SL_slash_apply]
  unfold candidate
  rw [invariant A h18, scaled _ _ (dvd_mul_of_dvd_left (by decide : 3 ∣ 24) t) A h3,
    mul_pow, ← pow_mul, show 4*(3*N) = 12*N by omega, _root_.zpow_neg, _root_.zpow_natCast]
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (denom_ne_zero _ z)),mul_one]

def candidateForm (t : ℕ) (ht : 0 < t) (N : ℕ) :
    SlashInvariantForm (↑(CongruenceSubgroup.Gamma1 (72*t)) : Subgroup (GL (Fin 2) ℝ))
      (↑(12*N) : ℤ) where
  toFun := candidate t ht N
  slash_action_eq' g hg := by
    obtain ⟨A,hA,rfl⟩ := hg
    exact candidate_slash t ht N A hA

lemma dilated_holo (n : ℕ) (hn : 0 < n) :
    MDiff (fun z : ℍ => f (dilate n hn z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let g : ℂ → ℂ := fun z => ModularForm.eta ((n:ℂ)*z)^8
  have hh : DifferentiableOn ℂ g {z | 0 < z.im} := by
    intro z hz
    have hm : (n:ℂ)*z ∈ upperHalfPlaneSet := by
      change 0 < ((n:ℂ)*z).im
      simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
      exact mul_pos (by positivity) hz
    exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hm).comp z
      (differentiableAt_const _ |>.mul differentiableAt_id)).pow 8 |>.differentiableWithinAt
  refine hh.congr fun z hz => ?_
  simp [f,dilate,g,ofComplex_apply_of_im_pos hz]

lemma candidate_holo (t : ℕ) (ht : 0 < t) (N : ℕ) :
    MDiff (candidate t ht N) := by
  have hz (z : ℍ) : f (dilate 6 (by decide) z) ≠ 0 :=
    pow_ne_zero _ (ModularForm.eta_ne_zero (dilate 6 (by decide) z).im_pos)
  exact ((dilated_holo 3 (by decide)).div (dilated_holo 6 (by decide)) hz).mul
    ((dilated_holo (24*t) (by positivity)).pow (3*N))

open Filter Topology
lemma triangular {n : ℤ} (hn : 0 < n) (M : FixedDetMatrix (Fin 2) ℤ n) :
    ∃ (B : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧ a*d = n ∧
      M.val = B.val * !![a,b;0,d] := by
  induction M using FixedDetMatrices.induction_on hn.ne' with
  | h0 A hc ha _ _ =>
    have hdet := A.property
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    refine ⟨1,A.val 0 0,A.val 0 1,A.val 1 1,ha,?_,hdet,?_⟩
    · nlinarith
    · change A.val = (1 : Matrix (Fin 2) (Fin 2) ℤ) * _
      rw [one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc]
  | hS A ih =>
    obtain ⟨B,a,b,d,ha,hd,h,e⟩ := ih
    refine ⟨S*B,a,b,d,ha,hd,h,?_⟩
    change S.val * A.val = (S.val * B.val) * _
    rw [e,Matrix.mul_assoc]
  | hT A ih =>
    obtain ⟨B,a,b,d,ha,hd,h,e⟩ := ih
    refine ⟨T*B,a,b,d,ha,hd,h,?_⟩
    change T.val * A.val = (T.val * B.val) * _
    rw [e,Matrix.mul_assoc]

lemma factor (n : ℕ) (hn : 0 < n) (A : SL(2, ℤ)) :
    ∃ (B : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧ a*d = n ∧
      (n:ℤ)*A 0 0 = B 0 0*a ∧ (n:ℤ)*A 0 1 = B 0 0*b+B 0 1*d ∧
      A 1 0 = B 1 0*a ∧ A 1 1 = B 1 0*b+B 1 1*d := by
  let M : FixedDetMatrix (Fin 2) ℤ n := ⟨!![(n:ℤ)*A 0 0,(n:ℤ)*A 0 1;A 1 0,A 1 1],by
    have hh := A.property
    rw [Matrix.det_fin_two] at hh
    simp [Matrix.det_fin_two]
    linear_combination (n:ℤ)*hh⟩
  obtain ⟨B,a,b,d,ha,hd,h,e⟩ := triangular (by positivity) M
  refine ⟨B,a,b,d,ha,hd,h,?_⟩
  have he (i j : Fin 2) := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m i j) e
  have h1 := he 0 0
  have h2 := he 0 1
  have h3 := he 1 0
  have h4 := he 1 1
  simp [M,Matrix.mul_apply,Fin.sum_univ_two] at h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

def affine (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) : ℍ :=
  ⟨((a:ℂ)*z+b)/d, by
    rw [div_eq_mul_inv, ← ofReal_intCast d, ← ofReal_inv, mul_im]
    simp
    have := z.im_pos
    positivity⟩

lemma affine_im (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    (affine a b d ha hd z).im = ((a:ℝ)/d)*z.im := by
  change (((a:ℂ)*z+b)/d).im = _
  rw [div_eq_mul_inv, ← ofReal_intCast d, ← ofReal_inv, mul_im]
  simp
  ring

lemma transform (n : ℕ) (hn : 0 < n) (A : SL(2, ℤ)) :
    ∃ (a b d : ℤ) (ha : 0 < a) (hd : 0 < d), a*d = n ∧ ∀ z : ℍ,
      discriminant (dilate n hn (A • z)) =
        discriminant (affine a b d ha hd z) * (denom A z / (d:ℂ))^12 := by
  obtain ⟨B,a,b,d,ha,hd,h,h1,h2,h3,h4⟩ := factor n hn A
  refine ⟨a,b,d,ha,hd,h,fun z => ?_⟩
  let w := affine a b d ha hd z
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : denom B w = denom A z / (d:ℂ) := by
    change (((B 1 0 : ℤ) : ℝ) : ℂ) * (((a:ℂ)*z+b)/d) + (((B 1 1 : ℤ) : ℝ) : ℂ) =
      ((((A 1 0 : ℤ) : ℝ) : ℂ)*z+(((A 1 1 : ℤ) : ℝ) : ℂ))/d
    rw [h3,h4]
    push_cast
    field_simp
    ring
  have he' : B • w = dilate n hn (A • z) := by
    apply UpperHalfPlane.ext
    change ↑(B • w) = (n:ℂ) * ↑(A • z)
    rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
    have h1' := congrArg (Int.castRingHom ℂ) h1
    have h2' := congrArg (Int.castRingHom ℂ) h2
    simp [w, affine,h3,h4] at h1' h2' ⊢
    conv_rhs => rw [← mul_div_assoc, mul_add, ← mul_assoc, h1', h2']
    conv_rhs => rw [← div_div_div_cancel_right₀ hd0]
    congr 1 <;> field_simp <;> ring
  have hB := congrFun (SlashInvariantForm.slash_action_generators_SL2Z
    discriminant_S_invariant discriminant_T_invariant B) w
  rw [SL_slash_apply, he', he, _root_.zpow_neg, _root_.zpow_ofNat] at hB
  exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (div_ne_zero (denom_ne_zero _ _) hd0))).mp hB

def scaledDisc (n : ℕ) (hn : 0 < n) (A : SL(2, ℤ)) (z : ℍ) : ℂ :=
  discriminant (dilate n hn (A • z)) / (denom A z)^12

lemma decay (n : ℕ) (hn : 0 < n) (A : SL(2, ℤ)) :
    ∃ α C : ℝ, 1 ≤ n*α ∧ α ≤ n ∧ 0 < C ∧
      Tendsto (fun z : ℍ => ‖scaledDisc n hn A z‖ * Real.exp (2*π*α*z.im)) atImInfty (𝓝 C) := by
  obtain ⟨a,b,d,ha,hd,h,eq⟩ := transform n hn A
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have he : (a:ℝ)*d = n := by exact_mod_cast h
  let w := affine a b d ha hd
  refine ⟨(a:ℝ)/d,1/(d:ℝ)^12,?_,?_,by positivity,?_⟩
  · rw [← he, mul_div_assoc', le_div_iff₀ (by positivity : 0 < (d:ℝ))]
    nlinarith
  · rw [div_le_iff₀ (by positivity : 0 < (d:ℝ)), ← he]
    nlinarith
  have tw : Tendsto w atImInfty atImInfty := by
    apply tendsto_comap_iff.mpr
    simp only [Function.comp_def, w, affine_im]
    exact (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap).const_mul_atTop
      (by positivity)
  have lim := (tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp tw).norm.div_const ((d:ℝ)^12)
  rw [norm_one] at lim
  apply lim.congr'
  filter_upwards with z
  have hnz := denom_ne_zero (A : GL (Fin 2) ℝ) z
  have hs : scaledDisc n hn A z = discriminant (w z) / (d:ℂ)^12 := by
    unfold w
    rw [scaledDisc, eq, div_pow]
    field_simp
  have hq : ‖Periodic.qParam 1 ↑(w z)‖ = Real.exp (-(2*π*((a:ℝ)/d)*z.im)) := by
    simp [Periodic.qParam, Complex.norm_exp, w, affine_im]
    ring_nf
  rw [hs, norm_div, norm_pow, ← Complex.ofReal_intCast d, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (d:ℝ)), discriminant_eq_q_prod,
    norm_mul, hq, Real.exp_neg]
  simp only [Function.comp_apply]
  field_simp

lemma cube (z : ℍ) : (f z)^3 = discriminant z := by
  unfold f discriminant
  rw [← pow_mul]

lemma cube_slash (t : ℕ) (ht : 0 < t) (N : ℕ) (A : SL(2, ℤ)) (z : ℍ) :
    ((candidate t ht N ∣[(↑(12*N) : ℤ)] A) z)^3 =
      scaledDisc 3 (by decide) A z / scaledDisc 6 (by decide) A z *
        scaledDisc (24*t) (by positivity) A z ^ (3*N) := by
  rw [SL_slash_apply, candidate_eq, quotient, mul_pow, mul_pow, div_pow, cube, cube,
    _root_.zpow_neg, _root_.zpow_natCast]
  unfold scaledDisc
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ (denom_ne_zero _ z)), div_pow]
  rw [← pow_mul, mul_comm N 3, inv_pow, ← pow_mul, ← pow_mul]
  rw [show 12*N*3=12*(3*N) by ring]
  ring

lemma vanishes (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 72*t ≤ N) (A : SL(2, ℤ)) :
    IsZeroAtImInfty (candidate t ht N ∣[(↑(12*N) : ℤ)] A) := by
  obtain ⟨x,C,hx,_,_,lx⟩ := decay 3 (by decide) A
  obtain ⟨y,D,_,hy,hD,ly⟩ := decay 6 (by decide) A
  obtain ⟨w,E,hw,_,_,lw⟩ := decay (24*t) (by positivity) A
  push_cast at hx hy hw
  have hw0 : 0 ≤ w := by nlinarith [show (0:ℝ) ≤ t by positivity]
  have hn' : 72*(t:ℝ) ≤ N := by exact_mod_cast hn
  have hneg : 2*π*(y-x-↑(3*N)*w) < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn' hw0]
  have hi : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have h := ((lx.div ly hD.ne').mul (lw.pow (3*N))).mul
    (Real.tendsto_exp_atBot.comp (hi.const_mul_atTop_of_neg hneg))
  rw [mul_zero] at h
  let g := candidate t ht N ∣[(↑(12*N) : ℤ)] A
  have hc : Tendsto (fun z => ‖g z‖ ^ 3) atImInfty (𝓝 0) := by
    refine h.congr fun z => ?_
    dsimp only [Function.comp_apply,Pi.div_apply,g]
    rw [← norm_pow, cube_slash, norm_mul, norm_div, norm_pow,
      mul_div_mul_comm, mul_pow, ← Real.exp_nat_mul, ← Real.exp_sub]
    rw [mul_mul_mul_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show 2*π*x*z.im - 2*π*y*z.im + ↑(3*N)*(2*π*w*z.im) +
        2*π*(y-x-↑(3*N)*w)*z.im = 0 by ring, Real.exp_zero, mul_one]
  have hr := hc.rpow_const (p := (↑(3:ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at hr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact hr.congr fun z => Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide : (3:ℕ) ≠ 0)

def cusp (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 72*t ≤ N) :
    CuspForm (↑(CongruenceSubgroup.Gamma1 (72*t)) : Subgroup (GL (Fin 2) ℝ))
      (↑(12*N) : ℤ) where
  __ := candidateForm t ht N
  holo' := candidate_holo t ht N
  zero_at_cusps' hc := by
    let : NeZero (72*t) := ⟨by positivity⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    exact vanishes t ht N hn γ

end EtaEight
end

noncomputable section
namespace EtaEight
open Filter Topology PowerSeries ModularForm

def series (f : ℂ → ℂ) : PowerSeries ℂ :=
  mk fun n => (↑n.factorial)⁻¹ * iteratedDeriv n f 0

lemma series_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    series (fun z => f z * g z) = series f * series g := by
  change series (f * g) = _
  ext
  simp only [series, coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

lemma series_one : series (fun _ => 1) = 1 := by
  ext n
  cases n <;> simp [series,iteratedDeriv_const]

lemma series_id : series (fun z => z) = X := by
  ext n
  simp only [series, coeff_mk, iteratedDeriv_fun_id_zero, coeff_X]
  split <;> simp_all

lemma series_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    series (fun z => (f z)^m) = series f ^ m := by
  induction m with
  | zero => simpa using series_one
  | succ m ih =>
    simp only [pow_succ]
    rw [series_mul (f := fun z => f z ^ m) (hf.pow m) hf, ih]

lemma series_prod (s : Finset ℕ) (d : ℕ) (hd : d ≠ 0) :
    series (fun q => ∏ i ∈ s, (1 - (q^d)^(i+1))) =
      expand d hd (∏ i ∈ s, (1 - X^(i+1))) := by
  induction s using Finset.induction_on with
  | empty => simpa using series_one
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, map_mul, map_sub, map_pow, map_one, expand_X]
    have hs : AnalyticAt ℂ (fun q : ℂ => ∏ i ∈ s, (1 - (q^d)^(i+1))) 0 :=
      (show Differentiable ℂ (fun q : ℂ => ∏ i ∈ s, (1 - (q^d)^(i+1))) by fun_prop).analyticAt _
    rw [series_mul (f := fun q => 1 - (q^d)^(a+1)) (by fun_prop) hs, ih]
    simp only [map_prod, map_sub,map_pow,map_one,expand_X]
    congr 1
    have hu : series (fun q => 1 - (q^d)^(a+1)) =
        series (fun _ => 1) - series (fun q => (q^d)^(a+1)) := by
      ext n
      cases n <;> simp [series, iteratedDeriv_const_sub, iteratedDeriv_const]
    rw [hu,series_one,series_pow (f := fun q => q^d) (by fun_prop),series_pow (f := fun z => z) (by fun_prop),series_id]

def euler (d : ℕ) (q : ℂ) := ∏' i : ℕ, (1 - (q^d)^(i+1))

lemma series_euler (d : ℕ) (hd : d ≠ 0) :
    series (euler d) = expand d hd (pentagonalSeries ℂ) := by
  let U := Metric.ball (0 : ℂ) 1
  let F := fun (s : Finset ℕ) (q : ℂ) => ∏ i ∈ s, (1 - (q^d)^(i+1))
  have hm : Set.MapsTo (fun q => q^d) U U := by
    intro q hq
    simp only [U,Metric.mem_ball,dist_zero_right,norm_pow] at *
    exact pow_lt_one₀ (norm_nonneg _) hq hd
  have hh : TendstoLocallyUniformlyOn F (euler d) atTop U :=
    (multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.comp
      _ hm (by fun_prop))
  have ha (s : Finset ℕ) (n : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv n (F s)) U := by
    induction n with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (show Differentiable ℂ (F s) by unfold F; fun_prop).differentiableOn.analyticOnNhd Metric.isOpen_ball
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  ext n
  have hl : TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (F s))
      (iteratedDeriv n (euler d)) atTop U := by
    induction n with
    | zero => simpa using hh
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (.of_forall fun s => (ha s n).differentiableOn) Metric.isOpen_ball
  have ht : Tendsto (fun s => (series (F s)).coeff n) atTop (𝓝 ((series (euler d)).coeff n)) := by
    simp only [series,coeff_mk]
    exact (hl.tendsto_at (Metric.mem_ball_self zero_lt_one)).const_mul _
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [coeff_prod_one_sub_X_pow_eventually_eq ℂ (n/d)] with s h
  unfold F
  rw [series_prod s d hd,coeff_expand,coeff_expand,h]

open UpperHalfPlane Function Complex Matrix CongruenceSubgroup
open scoped MatrixGroups Real

lemma euler_analytic (d : ℕ) (hd : d ≠ 0) : AnalyticAt ℂ (euler d) 0 := by
  have ha := differentiableOn_tprod_one_sub_pow.analyticOnNhd Metric.isOpen_ball 0
    (Metric.mem_ball_self zero_lt_one)
  have he : AnalyticAt ℂ (fun q : ℂ => q^d) 0 := by fun_prop
  have hb : AnalyticAt ℂ (fun q : ℂ => ∏' i : ℕ, (1 - q^(i+1))) ((0:ℂ)^d) := by
    rwa [zero_pow hd]
  exact AnalyticAt.comp (f := fun q : ℂ => q^d) hb he

lemma eta_dilated (n k : ℕ) (hn : 0 < n) (h : 3*k = n) (z : ℍ) :
    f (dilate n hn z) = Periodic.qParam 1 z ^ k * euler n (Periodic.qParam 1 z) ^ 8 := by
  have hq : Periodic.qParam 1 ((n:ℂ)*z) = Periodic.qParam 1 z ^ n := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hp : (Periodic.qParam 24 ((n:ℂ)*z))^8 = Periodic.qParam 1 z ^ k := by
    subst n
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [f,dilate,ModularForm.eta,eta_q,mul_pow,hp,hq,euler]

lemma cleared (t : ℕ) (ht : 0 < t) (N : ℕ) (z : ℍ) :
    Periodic.qParam 1 z * candidate t ht N z * euler 6 (Periodic.qParam 1 z)^8 =
      euler 3 (Periodic.qParam 1 z)^8 * (Periodic.qParam 1 z ^ (24*t) * euler (24*t) (Periodic.qParam 1 z)^24)^N := by
  have hu : f (dilate 6 (by decide) z) ≠ 0 :=
    pow_ne_zero _ (ModularForm.eta_ne_zero (dilate 6 (by decide) z).im_pos)
  rw [eta_dilated 6 2 _ rfl] at hu
  have hq := left_ne_zero_of_mul_eq_one (show Periodic.qParam 1 z * (Periodic.qParam 1 z)⁻¹ = 1 from
    mul_inv_cancel₀ (Complex.exp_ne_zero _))
  have he : euler 6 (Periodic.qParam 1 z) ≠ 0 := by intro h; simp [h] at hu
  rw [candidate_eq,quotient,← cube,eta_dilated 3 1 _ rfl,eta_dilated 6 2 _ rfl,
    eta_dilated (24*t) (8*t) _ (by ring),mul_pow,← pow_mul,← pow_mul,
    show 8*t*3 = 24*t by ring,show 8*3 = 24 by decide]
  field_simp

lemma period (L : ℕ) : (1:ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  let T : SL(2, ℤ) := ⟨!![1,1;0,1],by simp [Matrix.det_fin_two]⟩
  refine ⟨T,(Gamma1_mem _ _).mpr (by simp [T]),?_⟩
  ext i j
  change (T i j : ℝ) = (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [T]

lemma identity (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 72*t ≤ N) :
    X * qExpansion 1 (cusp t ht N hn) * (expand 6 (by decide) (pentagonalSeries ℂ))^8 =
      (expand 3 (by decide) (pentagonalSeries ℂ))^8 *
        (expand (24*t) (by positivity) (X * (pentagonalSeries ℂ)^24))^N := by
  let F := cusp t ht N hn
  let G := cuspFunction 1 F
  have ha : AnalyticAt ℂ G 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero F one_pos (period _)
  have he : (fun q => q * G q * euler 6 q^8) =ᶠ[𝓝 (0:ℂ)]
      (fun q => euler 3 q^8 * (q ^ (24*t) * euler (24*t) q^24)^N) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with q hq
    by_cases hz : q = 0
    · have hN : N ≠ 0 := by omega
      simp [hz,zero_pow (show 24*t ≠ 0 by positivity),zero_pow hN]
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hz
    have hc := cleared t ht N ⟨_,him⟩
    simpa only [G,cuspFunction,Periodic.cuspFunction_eq_of_nonzero 1 _ hz,
      Function.comp_apply,ofComplex_apply_of_im_pos him, Periodic.qParam_right_inv one_ne_zero hz]
      using! hc
  have hs : series (fun q => q * G q * euler 6 q^8) =
      series (fun q => euler 3 q^8 * (q ^ (24*t) * euler (24*t) q^24)^N) := by
    ext n
    simp only [series,coeff_mk,he.iteratedDeriv_eq]
  have h3 := euler_analytic 3 (by decide)
  have h6 := euler_analytic 6 (by decide)
  have ht' := euler_analytic (24*t) (by positivity)
  have hid : AnalyticAt ℂ (fun q : ℂ => q) 0 := by fun_prop
  have hprod : AnalyticAt ℂ (fun q => q^(24*t) * euler (24*t) q^24) 0 :=
    (hid.pow _).mul (ht'.pow _)
  rw [series_mul (f := fun q => q * G q) (g := fun q => euler 6 q^8)
      (hid.mul ha) (h6.pow _),series_mul hid ha, series_pow h6,
    series_mul (f := fun q => euler 3 q^8) (g := fun q => (q^(24*t) * euler (24*t) q^24)^N)
      (h3.pow _) (hprod.pow _),series_pow h3,series_pow hprod,
    series_mul (f := fun q => q^(24*t)) (g := fun q => euler (24*t) q^24)
      (hid.pow _) (ht'.pow _),series_pow hid,series_pow ht',series_id,
    series_euler 6 (by decide),series_euler 3 (by decide),series_euler (24*t) (by positivity)] at hs
  rw [map_mul,map_pow,expand_X]
  exact hs

end EtaEight
end

noncomputable section
namespace EtaEight
open PowerSeries PowerSeries.WithPiTopology
open Finset.HasAntidiagonal
open scoped Classical

def part : PowerSeries ℤ := mk fun m => (Nat.partitionNumber m : ℤ)

lemma cancel : part * pentagonalSeries ℤ = 1 := by
  have hp : HasProd (fun i : ℕ => ∑' j : ℕ, (X ^ ((i+1)*j) : PowerSeries ℤ)) part := by
    simpa [part,Nat.partitionNumber,Nat.Partition.restricted] using
      Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have h := hp.mul (hasProd_one_sub_X_pow ℤ)
  have he (i : ℕ) :
      (∑' j : ℕ, (X ^ ((i+1)*j) : PowerSeries ℤ)) * (1 - X^(i+1)) = 1 := by
    simp_rw [pow_mul]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  simp_rw [he] at h
  exact h.unique hasProd_one

lemma map_pent {R : Type} [CommRing R] (f : ℤ →+* R) :
    PowerSeries.map f (pentagonalSeries ℤ) = pentagonalSeries R := by
  ext n
  rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := hn
    simp
  · rw [coeff_pentagonalSeries_eq_zero _ hn,coeff_pentagonalSeries_eq_zero _ hn,map_zero]

lemma pent_mod :
    pentagonalSeries (ZMod 2) = mk fun m =>
      if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0 := by
  ext n
  rw [coeff_mk]
  split
  · rename_i h
    obtain ⟨k,hk⟩ := h
    have he := two_mul_natCast_pentagonal k
    rw [show n = pentagonal k by omega,coeff_pentagonalSeries_pentagonal]
    rcases Int.units_eq_one_or (Int.negOnePow k) with h|h <;> rw [h] <;> norm_num
    decide
  · rename_i h
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨k,rfl⟩
    exact h ⟨k,two_mul_natCast_pentagonal k⟩

lemma eighth (u : PowerSeries (ZMod 2)) : u^8 = expand 8 (by decide) u := by
  change u^8 = expand (2*(2*2)) (by decide) u
  rw [expand_mul 2 (by decide) 4 (by decide),
    expand_mul 2 (by decide) 2 (by decide),PartitionSieve.square_expand,PartitionSieve.square_expand,PartitionSieve.square_expand]
  ring

def B (t : ℕ) (ht : 0 < t) (N : ℕ) : PowerSeries ℤ :=
  (expand 3 (by decide) (pentagonalSeries ℤ))^8 *
    (expand (24*t) (by positivity) (X * (pentagonalSeries ℤ)^24))^N *
    (expand 6 (by decide) part)^8

lemma complex_B (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 72*t ≤ N) :
    PowerSeries.map (Int.castRingHom ℂ) (B t ht N) =
      X * UpperHalfPlane.qExpansion 1 (cusp t ht N hn) := by
  have hc := congrArg (PowerSeries.map (Int.castRingHom ℂ)) cancel
  simp only [map_mul,map_one,map_pent] at hc
  simp only [B,map_mul (PowerSeries.map _),map_pow (PowerSeries.map _),map_expand,map_pent,map_X]
  rw [← identity t ht N hn,mul_assoc (X * _), ← mul_pow, ← map_mul,
    mul_comm (pentagonalSeries ℂ),hc,map_one,one_pow,mul_one]

lemma parity_B (t : ℕ) (ht : 0 < t) (N : ℕ) :
    let P := PowerSeries.map (Int.castRingHom (ZMod 2)) part
    PowerSeries.map (Int.castRingHom (ZMod 2)) (B t ht N) * expand 24 (by decide) P =
      expand 48 (by decide) P *
        (expand (24*t) (by positivity) (X * (pentagonalSeries (ZMod 2))^24))^N := by
  intro P
  have hc : P * pentagonalSeries (ZMod 2) = 1 := by
    simpa only [map_mul,map_one,map_pent] using
      congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) cancel
  have he : expand 24 (by decide) P * expand 24 (by decide) (pentagonalSeries (ZMod 2)) = 1 := by
    rw [← map_mul,hc,map_one]
  simp only [B,map_mul (PowerSeries.map _),map_pow (PowerSeries.map _),map_expand,map_pent,map_X,eighth]
  rw [← expand_mul,← expand_mul]
  change expand 24 _ _ * _ * expand 48 _ P * expand 24 _ P = _
  linear_combination (expand 48 (by decide) P *
    (expand (24*t) (by positivity) (X * (pentagonalSeries (ZMod 2))^24))^N) * he

lemma integral (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 72*t ≤ N) :
    ∃ b : ℕ → ℤ, (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 (cusp t ht N hn)).coeff m = (b m : ℂ)) ∧
      X * (mk fun m => (b m : ZMod 2)) =
        PowerSeries.map (Int.castRingHom (ZMod 2)) (B t ht N) := by
  refine ⟨fun m => coeff (m+1) (B t ht N),?_,?_⟩
  · intro m
    have h := congrArg (coeff (m+1)) (complex_B t ht N hn)
    rw [coeff_map,coeff_succ_X_mul] at h
    exact h.symm
  · ext n
    cases n with
    | zero =>
      have h := congrArg (coeff 0) (complex_B t ht N hn)
      rw [coeff_map,Int.coe_castRingHom,coeff_zero_eq_constantCoeff (R := ℂ),map_mul,constantCoeff_X,
        zero_mul] at h
      have hz : coeff 0 (B t ht N) = 0 := by
        change ((coeff 0 (B t ht N) : ℤ) : ℂ) = 0 at h
        exact_mod_cast h
      rw [coeff_map,hz,map_zero,coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul]
    | succ n => rw [coeff_succ_X_mul,coeff_mk,coeff_map]; rfl

end EtaEight

open EtaEight PowerSeries

theorem PartitionSieve.unsieved : PartitionSieve.H1 := by
  unfold PartitionSieve.H1
  intro P pent delta t ht
  let K := 72*t
  have hn : 72*t ≤ 2^K := Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨b,hb,he⟩ := integral t ht (2^K) hn
  refine ⟨K,72*t,↑(12*(2^K) : ℕ),cusp t ht (2^K) hn,b,by positivity,hb,?_⟩
  have hp : P = PowerSeries.map (Int.castRingHom (ZMod 2)) part := by
    ext n
    simp [P,part]
  have hd : delta = X * pentagonalSeries (ZMod 2)^24 := by rw [pent_mod]
  rw [he,hp,hd]
  exact parity_B t ht (2^K)

end

noncomputable section
open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups Pointwise ModularForm Real
namespace Progression
abbrev grp (L : ℕ) : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma1 L)

lemma entry {N : ℕ} {a : ℤ} (h : (a : ZMod N) = 1) :
    ∃ b : ℤ, a = 1 + N*b := by
  have hd : (N : ℤ) ∣ a-1 := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [h]
  obtain ⟨b,hb⟩ := hd
  exact ⟨b,by omega⟩

lemma commonLevel (L d j : ℕ) (hd : 0 < d) :
    grp (L*d^2) ≤ ConjAct.toConjAct (upperRightHom ((j:ℝ)/d))⁻¹ • grp L := by
  intro g hg
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
    ConjAct.toConjAct_smul]
  obtain ⟨A,hA,rfl⟩ := hg
  obtain ⟨ha,he,hc⟩ := (Gamma1_mem _ _).mp hA
  obtain ⟨a,ha⟩ := entry ha
  obtain ⟨e,he⟩ := entry he
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  push_cast at ha he hc
  let B : SL(2, ℤ) := ⟨!![1+L*((d:ℤ)^2*a+j*d*c), A 0 1 + L*(j*(d:ℤ)*(e-a)-(j:ℤ)^2*c);
    A 1 0, 1+L*((d:ℤ)^2*e-j*d*c)], by
      have hh := A.property
      rw [Matrix.det_fin_two,ha,he,hc] at hh
      simp [Matrix.det_fin_two,hc]
      linear_combination hh⟩
  refine ⟨B, (Gamma1_mem _ _).mpr ?_, ?_⟩
  · simp [B,hc]
  · ext x y
    change (B x y : ℝ) = (!![1,(j:ℝ)/d;0,1] * (A.val.map (Int.cast : ℤ → ℝ)) *
      !![1,-((j:ℝ)/d);0,1]) x y
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    fin_cases x <;> fin_cases y <;>
      simp [B, ha, he, hc] <;>
      (field_simp; ring)

lemma period (L : ℕ) : (1:ℝ) ∈ (grp L).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  let T : SL(2, ℤ) := ⟨!![1,1;0,1],by simp [Matrix.det_fin_two]⟩
  refine ⟨T,(Gamma1_mem _ _).mpr (by simp [T]),?_⟩
  ext i j
  change (T i j : ℝ) = (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [T]

def restrict {U V : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : U ≤ V)
    (F : CuspForm V k) : CuspForm U k where
  toFun := F
  slash_action_eq' g hg := F.slash_action_eq' g (h hg)
  holo' := F.holo'
  zero_at_cusps' hc := F.zero_at_cusps' (IsCusp.mono h hc)

def move {L : ℕ} {k : ℤ} (F : CuspForm (grp L) k) (d j : ℕ) (hd : 0 < d) :
    CuspForm (grp (L*d^2)) k :=
  restrict (commonLevel L d j hd) (CuspForm.translate F _)

lemma move_eval {L : ℕ} {k : ℤ} (F : CuspForm (grp L) k) (d j : ℕ) (hd : 0 < d) (z : ℍ) :
    move F d j hd z = F (((j:ℝ)/d) +ᵥ z) := by
  let x := (j:ℝ)/d
  change (⇑F ∣[k] (upperRightHom x)) z = _
  have g : upperRightHom x • z = x +ᵥ z := by
    ext
    simp [UpperHalfPlane.coe_smul, σ, num, denom, Matrix.det_fin_two, add_comm]
  rw [slash_apply, g]
  simp [σ, denom, Matrix.det_fin_two, x]

open Function.Periodic
def root (d : ℕ) := Complex.exp (2 * π * Complex.I / d)

lemma param (d j : ℕ) (z : ℍ) :
    qParam 1 ↑(((j:ℝ)/d) +ᵥ z) = root d ^ j * qParam 1 z := by
  rw [coe_vadd]
  simp only [root, qParam, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one,
    div_one, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

def weight (d a j : ℕ) : ℂ := (root d ^ j) ^ (d+1-a) / d

lemma orthogonal (d a m : ℕ) (hd : 0 < d) (ha : a < d) :
    (∑ j ∈ Finset.range d, weight d a j * (root d ^ j)^m) =
      if (m+1)%d = a then 1 else 0 := by
  let e := d+1-a+m
  have hr : IsPrimitiveRoot (root d) d := Complex.isPrimitiveRoot_exp d hd.ne'
  have test : d ∣ e ↔ (m+1)%d = a := by
    have hh : e + a = m + 1 + d := by unfold e; omega
    constructor
    · intro he
      have h := congrArg (· % d) hh
      simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd he, Nat.mod_eq_of_lt ha] using h.symm
    · intro he
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.add_right_cancel' a
      rw [hh, zero_add]
      simpa only [Nat.ModEq,Nat.add_mod_right,Nat.mod_eq_of_lt ha] using he
  have aux (j : ℕ) : weight d a j * (root d ^ j)^m = (root d ^ e)^j / d := by
    unfold weight
    rw [div_mul_eq_mul_div, ← pow_add, ← pow_mul, mul_comm, pow_mul]
  simp_rw [aux]
  rw [← Finset.sum_div]
  split <;> rename_i h
  · rw [(hr.pow_eq_one_iff_dvd e).mpr (test.mpr h)]
    simp [hd.ne']
  · have ne : root d ^ e ≠ 1 := fun hh => h (test.mp ((hr.pow_eq_one_iff_dvd e).mp hh))
    have hg := geom_sum_mul (root d ^ e) d
    rw [← pow_mul, mul_comm e d, pow_mul, hr.pow_eq_one, one_pow, sub_self] at hg
    rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr ne), zero_div]

def project {L : ℕ} {k : ℤ} (F : CuspForm (grp L) k) (d a : ℕ) (hd : 0 < d) :
    CuspForm (grp (L*d^2)) k :=
  ∑ j ∈ Finset.range d, weight d a j • move F d j hd

lemma eval_project {L : ℕ} {k : ℤ} (F : CuspForm (grp L) k) (d a : ℕ) (hd : 0 < d) (z : ℍ) :
    project F d a hd z = ∑ j ∈ Finset.range d, weight d a j * F (((j:ℝ)/d) +ᵥ z) := by
  let ev : CuspForm (grp (L*d^2)) k →+ ℂ :=
    { toFun := fun f => f z, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ j ∈ Finset.range d, weight d a j • move F d j hd) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    change (weight d a j • move F d j hd) z = _
    rw [_root_.smul_apply, smul_eq_mul, move_eval]

theorem projection_coeff {L : ℕ} {k : ℤ} (F : CuspForm (grp L) k)
    (d a : ℕ) (hd : 0 < d) (ha : a < d) (m : ℕ) :
    (qExpansion 1 (project F d a hd)).coeff m =
      if (m+1)%d = a then (qExpansion 1 F).coeff m else 0 := by
  let c (n : ℕ) := if (n+1)%d = a then (qExpansion 1 F).coeff n else 0
  have : Fact (IsCusp OnePoint.infty (grp L)) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods (by norm_num) (period L)⟩
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := c) (f := project F d a hd)
    (by norm_num : (0:ℝ) < 1) (period (L*d^2)) _ m
  intro z
  let term (j n : ℕ) := weight d a j *
    ((qExpansion 1 F).coeff n * qParam 1 ↑(((j:ℝ)/d) +ᵥ z)^n)
  have ht (j : ℕ) (_ : j ∈ Finset.range d) :
      HasSum (term j) (weight d a j * F (((j:ℝ)/d) +ᵥ z)) :=
    (ModularForm.hasSum_qExpansion F (by norm_num) (period L) _).mul_left _
  rw [eval_project]
  have hs := hasSum_sum ht
  have eq : (fun n => c n • qParam 1 z ^ n) =
      fun n => ∑ j ∈ Finset.range d, term j n := by
    funext n
    calc
      _ = (∑ j ∈ Finset.range d, weight d a j * (root d ^ j)^n) *
          ((qExpansion 1 F).coeff n * qParam 1 z ^ n) := by
        rw [orthogonal d a n hd ha, smul_eq_mul]
        unfold c
        split <;> simp
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        unfold term
        rw [param, mul_pow]
        ring
  rw [eq]
  exact hs

end Progression

theorem PartitionSieve.projected : PartitionSieve.H2 := by
  intro L k F b hL hb d a hd ha
  refine ⟨L*d^2, Progression.project F d a hd, by positivity, ?_⟩
  intro m
  rw [Progression.projection_coeff F d a hd ha m, hb]

end

open PartitionSieve PowerSeries
open scoped Classical
theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R1_H2_R1.H2 := by
  have eta := PartitionSieve.unsieved
  have sieve := PartitionSieve.projected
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
