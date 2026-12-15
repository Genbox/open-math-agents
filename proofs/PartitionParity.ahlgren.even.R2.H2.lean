import OMAReductions.R_PartitionParity_ahlgren_even_R2

/-!
# The explicit eta quotient for Ahlgren's partition parity argument

Credit: @Genbox

On Gamma0(2) the cube of eta(z)/eta(2z) has a character computed
by W modulo 16. The three cosets suffice to check the formula.
After scaling by 24 this character and the eighth-power character
both vanish on the required subgroup. Taking the 24th power at
each cusp reduces the estimates to those for the discriminant.
Multiplying by X clears the shift in the Euler product.
-/
/- The cubic multiplier of the eighth power of Dedekind ModularForm.eta. -/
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

end EtaEight
end

noncomputable section
open Function Complex Matrix Matrix.SpecialLinearGroup ModularForm ModularGroup EtaEight
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real ModularForm
namespace Weber
def R (z : ℍ) := ModularForm.eta z / ModularForm.eta (2*z)
def u := exp (2*π*I/24)
def V : SL(2, ℤ) := ⟨!![1,0;2,1], by simp [det_fin_two]⟩
lemma shift (z : ℂ) : ModularForm.eta (z+1) = u * ModularForm.eta z := by
  have hq : Periodic.qParam 1 (z+1) = Periodic.qParam 1 z := by
    simp [Periodic.qParam, mul_add]
    exact exp_periodic _
  have hu : Periodic.qParam 24 (z+1) = u * Periodic.qParam 24 z := by
    simp only [Periodic.qParam,u,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, eta_q, hq,hu,mul_assoc]
lemma tc (z : ℍ) : ((T • z : ℍ) : ℂ) = (z:ℂ)+1 := by rw [modular_T_smul]; simp [add_comm]
lemma RT (z : ℍ) : R (T • z) = u⁻¹ * R z := by
  unfold R
  rw [tc,show 2*((z:ℂ)+1)=2*z+1+1 by ring, shift,shift,shift]
  have hu : u ≠ 0 := exp_ne_zero _
  field_simp
lemma RS (z : ℍ) : R (S • dilate 2 (by decide) z) =
    sqrt 2 * ModularForm.eta (2*z) / ModularForm.eta z := by
  have hs (x : ℍ) : ModularForm.eta (-(↑x)⁻¹) = (sqrt I)⁻¹ * (sqrt x * ModularForm.eta x) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv x.2
  have hl : sqrt (2*(z:ℂ)) = sqrt 2 * sqrt z := by
    have hh := Complex.log_ofReal_mul (r:=2) (by norm_num) z.ne_zero
    push_cast at hh
    rw [sqrt_eq_exp (mul_ne_zero (by norm_num) z.ne_zero),sqrt_eq_exp (by norm_num : (2:ℂ) ≠ 0),
      sqrt_eq_exp z.ne_zero,hh,add_div,exp_add]
    rw [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have he := hs (dilate 2 (by decide) z)
  have hd : (dilate 2 (by decide) z : ℂ) = 2*z := by simp [dilate]
  rw [hd] at he
  unfold R
  have sc (x : ℍ) : ((S • x : ℍ) : ℂ) = -(x:ℂ)⁻¹ := by rw [modular_S_smul]; simp
  rw [sc,hd,show 2 * (-(2*(z:ℂ))⁻¹) = -(z:ℂ)⁻¹ by field_simp [z.ne_zero],he,hs,hl]
  have hi : sqrt I ≠ 0 := by rw [sqrt_eq_exp I_ne_zero]; exact exp_ne_zero _
  have hz : sqrt z ≠ 0 := by rw [sqrt_eq_exp z.ne_zero]; exact exp_ne_zero _
  field_simp
lemma RV (z : ℍ) : R (V • z) = u⁻¹ * R z := by
  have sur : ∃ w : ℍ, z = (S*T*T) • dilate 2 (by decide) w := by
    let x := (S*T*T)⁻¹ • z
    let w : ℍ := ⟨(x:ℂ)/2,by simpa using half_pos x.im_pos⟩
    have hw : dilate 2 (by decide) w = x := by
      apply UpperHalfPlane.ext
      simp [dilate,w]; ring
    exact ⟨w, by rw [hw]; exact (smul_inv_smul _ _).symm⟩
  obtain ⟨w,rfl⟩ := sur
  have hv : V*(S*T*T) = S := by decide +kernel
  have ht : T • (T • dilate 2 (by decide) w) = dilate 2 (by decide) (T • w) := by
    apply UpperHalfPlane.ext
    simp only [tc,show ∀ x : ℍ, (dilate 2 (by decide) x : ℂ) = 2*x from fun x => by simp [dilate]]
    ring
  rw [← mul_smul,hv,mul_smul,mul_smul,ht,RS,RS,tc,
    show 2*((w:ℂ)+1)=2*w+1+1 by ring, shift,shift,shift]
  have hu : u ≠ 0 := exp_ne_zero _
  field_simp

def W (A : SL(2, ℤ)) := 2*A 0 0*A 0 1 + A 0 0*A 1 0 + A 0 0^2 - 1
def fac (n : ℤ) := exp (-2*π*I*n/16)
lemma fac_step (m n : ℤ) (h : 16 ∣ m - n - 2) : fac m = fac n * (u⁻¹)^3 := by
  obtain ⟨k,hk⟩ := h
  have he : m = n+2+16*k := by omega
  unfold fac u
  rw [he,← exp_neg,← exp_nat_mul,← exp_add]
  conv_rhs => rw [← mul_one (exp _),← exp_int_mul_two_pi_mul_I (-k),← exp_add]
  congr 1
  push_cast
  ring

lemma entry (A B : SL(2, ℤ)) (i j : Fin 2) :
    (A*B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.val * B.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma four : ∀ a b c d : ZMod 4, a*d - b*c=1 → 2*c=0 →
    b*(c+d+a+2*b)=0 ∧ (a=1 ∨ a=3) := by decide +kernel

lemma arith (a b c d : ℤ) (he : a*d-b*c=1) (hc : 2 ∣ c) :
    4 ∣ b*(c+d+a+2*b) ∧ 8 ∣ a^2-1 := by
  have hz : (2:ZMod 4)*c = 0 := by
    obtain ⟨k,rfl⟩ := hc
    push_cast
    rw [← mul_assoc,show (2:ZMod 4)*2=0 by decide,zero_mul]
  have hx := congrArg (Int.castRingHom (ZMod 4)) he
  simp only [map_sub,map_mul,map_one,Int.coe_castRingHom] at hx
  obtain ⟨h,h'⟩ := four _ _ _ _ hx hz
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    push_cast
    exact h
  · rcases h' with h'|h'
    · obtain ⟨k,hk⟩ : (4:ℤ) ∣ a-1 := by apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp; simp [h']
      use 2*k^2+k
      rw [show a = 4*k+1 by omega]; ring
    · obtain ⟨k,hk⟩ : (4:ℤ) ∣ a-3 := by apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp; simp [h']
      use 2*k^2+3*k+1
      rw [show a = 4*k+3 by omega]; ring

def E (A : SL(2, ℤ)) := 2 ∣ A 1 0 ∧ ∀ z : ℍ, R (A • z)^3 = fac (W A) * R z^3
lemma step (A B : SL(2, ℤ)) (hb : ∀ z : ℍ, R (B • z) = u⁻¹ * R z)
    (hc : 2 ∣ A 1 0 ↔ 2 ∣ (A*B) 1 0)
    (hw : 2 ∣ A 1 0 → 16 ∣ W (A*B) - W A - 2) :
    E (A*B) ↔ E A := by
  unfold E
  rw [← hc]
  refine and_congr_right fun ha => ?_
  rw [fac_step _ _ (hw ha)]
  constructor
  · intro h z
    have hh := h (B⁻¹ • z)
    rw [mul_smul,smul_inv_smul] at hh
    rw [hh,mul_assoc,← mul_pow,← hb,smul_inv_smul]
  · intro h z
    rw [mul_smul,h,hb,mul_pow,mul_assoc]

lemma eT (A : SL(2, ℤ)) : E (A*T) ↔ E A := by
  apply step A T RT
  · rw [entry]; simp [T]
  · intro hc
    have he := A.property
    rw [det_fin_two] at he
    obtain ⟨k,hk⟩ := (arith _ _ _ _ he hc).2
    use k
    simp only [W,entry]
    simp [T]
    linear_combination 2*hk

lemma eV (A : SL(2, ℤ)) : E (A*V) ↔ E A := by
  apply step A V RV
  · rw [entry]; simp [V]
  · intro hc
    have he := A.property
    rw [det_fin_two] at he
    obtain ⟨k,hk⟩ := (arith _ _ _ _ he hc).1
    use k
    simp only [W,entry]
    simp [V]
    linear_combination 4*hk + 2*he

lemma eVi (A : SL(2, ℤ)) : E (A*V⁻¹) ↔ E A := by
  simpa only [inv_mul_cancel_right] using (eV (A*V⁻¹)).symm

lemma eN (A : SL(2, ℤ)) : E (A*(S*S)) ↔ E A := by
  rw [show S*S = V⁻¹*T*V⁻¹*T by decide +kernel, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    eT,eVi,eT,eVi]

def P (A : SL(2, ℤ)) := E A ∨ E (A*S⁻¹) ∨ E (A*(S*T)⁻¹)
lemma pS (A : SL(2, ℤ)) : P (A*S) ↔ P A := by
  have h : E (A*S) ↔ E (A*S⁻¹) := by
    simpa only [← mul_assoc,inv_mul_cancel_right] using eN (A*S⁻¹)
  have k : E (A*S*(S*T)⁻¹) ↔ E (A*(S*T)⁻¹) := by
    have hh : S*(S*T)⁻¹ = (S*T)⁻¹*(S*S)*V⁻¹*T := by decide +kernel
    rw [mul_assoc,hh,← mul_assoc,← mul_assoc,← mul_assoc,eT,eVi,eN]
  unfold P
  rw [h,mul_inv_cancel_right,k,or_left_comm]
lemma pT (A : SL(2, ℤ)) : P (A*T) ↔ P A := by
  have h : E (A*T*S⁻¹) ↔ E (A*(S*T)⁻¹) := by
    have hh : T*S⁻¹ = (S*T)⁻¹*V⁻¹ := by decide +kernel
    rw [mul_assoc,hh,← mul_assoc,eVi]
  unfold P
  rw [eT,h,_root_.mul_inv_rev,← mul_assoc (A*T),mul_inv_cancel_right]
  exact or_congr_right or_comm
lemma allP (g : SL(2, ℤ)) : P g := by
  have mem : g ∈ Subgroup.closure ({S,T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  have eq : ∀ A : SL(2, ℤ), P (A*g) ↔ P A := by
    induction mem using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact pS
      · exact pT
    | one => intro A; simp
    | mul x y _ _ hx hy => intro A; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro A; simpa only [inv_mul_cancel_right] using (hx (A*x⁻¹)).symm
  have hi : P 1 := by
    left
    have hw : W 1 = 0 := by decide
    refine ⟨by decide, fun z => ?_⟩
    simp [hw,fac]
  simpa only [one_mul] using (eq 1).mpr hi

lemma evenE (A : SL(2, ℤ)) (hc : 2 ∣ A 1 0) : E A := by
  have hd : ¬ (2:ℤ) ∣ A 1 1 := by
    intro h
    have he := A.property
    rw [det_fin_two] at he
    have hh := dvd_sub (dvd_mul_of_dvd_right h (A 0 0)) (dvd_mul_of_dvd_right hc (A 0 1))
    rw [he] at hh
    omega
  rcases allP A with h|h|h
  · exact h
  · have hh := h.1
    rw [entry,show S⁻¹ 0 0 = 0 by decide,show S⁻¹ 1 0 = -1 by decide] at hh
    omega
  · have hh := h.1
    rw [entry,show (S*T)⁻¹ 0 0 = 1 by decide,show (S*T)⁻¹ 1 0 = -1 by decide] at hh
    omega

def ratio (z : ℍ) := R (dilate 24 (by decide) z)
lemma ratio_eq (z : ℍ) : ratio z = ModularForm.eta (24*z) / ModularForm.eta (48*z) := by
  simp [ratio,R,dilate,← mul_assoc]
  norm_num

lemma ratio_cube (A : SL(2, ℤ)) (ha : (16:ℤ) ∣ A 0 0 - 1)
    (hc : (1152:ℤ) ∣ A 1 0) (z : ℍ) : ratio (A • z)^3 = ratio z^3 := by
  obtain ⟨c,hc⟩ := hc
  let B : SL(2, ℤ) := ⟨!![A 0 0, 24*A 0 1; 48*c, A 1 1], by
    have hh := A.property
    rw [Matrix.det_fin_two, hc] at hh
    simp [Matrix.det_fin_two]
    linear_combination hh⟩
  have hact : B • dilate 24 (by decide) z = dilate 24 (by decide) (A • z) := by
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply]
    change _ = (24:ℕ) * (↑(A • z) : ℂ)
    rw [coe_specialLinearGroup_apply]
    simp [B,dilate,hc, mul_div_assoc']
    ring
  have hw : (16:ℤ) ∣ W B := by
    obtain ⟨m,hm⟩ := ha
    use 3*A 0 0*(A 0 1+c) + m*(A 0 0+1)
    simp [W,B]
    linear_combination (A 0 0+1)*hm
  obtain ⟨k,hk⟩ := hw
  have hf : fac (W B) = 1 := by
    unfold fac
    rw [hk,← exp_int_mul_two_pi_mul_I (-k)]
    congr 1
    push_cast
    ring
  have hb : (2:ℤ) ∣ B 1 0 := by change (2:ℤ) ∣ 48*c; omega
  unfold ratio
  rw [← hact,(evenE B hb).2,hf,one_mul]

lemma ratio_eight (A : SL(2, ℤ)) (hc : (1152:ℤ) ∣ A 1 0) (z : ℍ) :
    ratio (A • z)^8 = ratio z^8 := by
  have hq (w : ℍ) : ratio w^8 = f (dilate 24 (by decide) w) / f (dilate 48 (by decide) w) := by
    rw [ratio_eq,div_pow]; simp [f,dilate]
  rw [hq,hq,scaled 24 _ (by decide) A (dvd_trans (by decide) hc),
      scaled 48 _ (by decide) A (dvd_trans (by decide) hc)]
  exact mul_div_mul_right _ _ (pow_ne_zero _ (denom_ne_zero _ z))

theorem ratio_invariant (t : ℕ) (A : SL(2, ℤ))
    (ha : A ∈ CongruenceSubgroup.Gamma1 (1152*t)) (z : ℍ) : ratio (A • z) = ratio z := by
  obtain ⟨h,_,hc⟩ := (CongruenceSubgroup.Gamma1_mem _ _).mp ha
  have h1 : (16:ℤ) ∣ A 0 0 - 1 := by
    apply dvd_trans _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (1152*t)).mp (by simp [h]))
    push_cast
    exact dvd_mul_of_dvd_left (by decide) _
  have h2 : (1152:ℤ) ∣ A 1 0 := by
    apply dvd_trans _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
    push_cast
    exact dvd_mul_right _ _
  have he := congrArg (fun x : ℂ => x^3) (ratio_cube A h1 h2 z)
  change (ratio (A • z)^3)^3 = (ratio z^3)^3 at he
  rw [← pow_mul,← pow_mul,show 3*3=8+1 by rfl,pow_succ _ 8,pow_succ _ 8,ratio_eight A h2] at he
  by_cases hz : ratio z = 0
  · have hh := ratio_cube A h1 h2 z
    simp [hz] at hh
    exact hh.trans hz.symm
  exact mul_left_cancel₀ (pow_ne_zero _ hz) he
end Weber
end

noncomputable section
open Function Complex Matrix Matrix.SpecialLinearGroup ModularForm ModularGroup EtaEight Filter Topology
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real ModularForm
namespace Weber
def candidate (t : ℕ) (ht : 0 < t) (N : ℕ) (z : ℍ) : ℂ :=
  ratio z * (f (dilate (24*t) (by positivity) z))^N

theorem candidate_slash (t : ℕ) (ht : 0 < t) (N : ℕ)
    (A : SL(2, ℤ)) (ha : A ∈ CongruenceSubgroup.Gamma1 (1152*t)) :
    candidate t ht N ∣[(↑(4*N) : ℤ)] A = candidate t ht N := by
  have hh := ((CongruenceSubgroup.Gamma1_mem _ _).mp ha).2.2
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  have h3 : (3:ℤ)*↑(24*t : ℕ) ∣ A 1 0 := by
    apply dvd_trans _ hd
    push_cast
    rw [← mul_assoc]
    exact mul_dvd_mul_right (by decide) _
  funext z
  rw [SL_slash_apply]
  unfold candidate
  rw [ratio_invariant t A ha, scaled _ _ (dvd_mul_of_dvd_left (by decide : 3 ∣ 24) t) A h3,
    mul_pow, ← pow_mul, _root_.zpow_neg, _root_.zpow_natCast]
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (denom_ne_zero _ z)),mul_one]


def candidateForm (t : ℕ) (ht : 0 < t) (N : ℕ) :
    SlashInvariantForm (↑(CongruenceSubgroup.Gamma1 (1152*t)) : Subgroup (GL (Fin 2) ℝ))
      (↑(4*N) : ℤ) where
  toFun := candidate t ht N
  slash_action_eq' g hg := by
    obtain ⟨A,hA,rfl⟩ := hg
    exact candidate_slash t ht N A hA

lemma eta_holo (n : ℕ) (hn : 0 < n) :
    MDiff (fun z : ℍ => ModularForm.eta (dilate n hn z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let g : ℂ → ℂ := fun z => ModularForm.eta ((n:ℂ)*z)
  have hh : DifferentiableOn ℂ g {z | 0 < z.im} := by
    intro z hz
    have hm : (n:ℂ)*z ∈ upperHalfPlaneSet := by
      change 0 < ((n:ℂ)*z).im
      simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
      exact mul_pos (by positivity) hz
    exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hm).comp z
      (differentiableAt_const _ |>.mul differentiableAt_id)) |>.differentiableWithinAt
  refine hh.congr fun z hz => ?_
  simp [dilate,g,ofComplex_apply_of_im_pos hz]

lemma candidate_holo (t : ℕ) (ht : 0 < t) (N : ℕ) :
    MDiff (candidate t ht N) := by
  have hz (z : ℍ) : ModularForm.eta (dilate 48 (by decide) z) ≠ 0 :=
    ModularForm.eta_ne_zero (dilate 48 (by decide) z).im_pos
  have he : ratio = fun z => ModularForm.eta (dilate 24 (by decide) z) /
      ModularForm.eta (dilate 48 (by decide) z) := by
    funext z; rw [ratio_eq]; simp [dilate]
  unfold candidate
  rw [he]
  exact ((eta_holo 24 (by decide)).div (eta_holo 48 (by decide)) hz).mul
    ((dilated_holo (24*t) (by positivity)).pow N)

lemma power_slash (t : ℕ) (ht : 0 < t) (N : ℕ) (A : SL(2, ℤ)) (z : ℍ) :
    ((candidate t ht N ∣[(↑(4*N) : ℤ)] A) z)^24 =
      scaledDisc 24 (by decide) A z / scaledDisc 48 (by decide) A z *
        scaledDisc (24*t) (by positivity) A z ^ (8*N) := by
  have hr (w : ℍ) : ratio w ^ 24 =
      discriminant (dilate 24 (by decide) w) / discriminant (dilate 48 (by decide) w) := by
    rw [ratio_eq, div_pow]; simp [discriminant,dilate]
  rw [SL_slash_apply, candidate, mul_pow, mul_pow, hr,
    _root_.zpow_neg, _root_.zpow_natCast]
  unfold scaledDisc
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ (denom_ne_zero _ z)), div_pow]
  unfold f discriminant
  simp only [← pow_mul,inv_pow]
  ring

lemma vanishes (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 144*t ≤ N) (A : SL(2, ℤ)) :
    IsZeroAtImInfty (candidate t ht N ∣[(↑(4*N) : ℤ)] A) := by
  obtain ⟨x,C,hx,_,_,lx⟩ := decay 24 (by decide) A
  obtain ⟨y,D,_,hy,hD,ly⟩ := decay 48 (by decide) A
  obtain ⟨w,E,hw,_,_,lw⟩ := decay (24*t) (by positivity) A
  push_cast at hx hy hw
  have hw0 : 0 ≤ w := by nlinarith [show (0:ℝ) ≤ t by positivity]
  have hn' : 144*(t:ℝ) ≤ N := by exact_mod_cast hn
  have hneg : 2*π*(y-x-↑(8*N)*w) < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn' hw0]
  have hi : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have h := ((lx.div ly hD.ne').mul (lw.pow (8*N))).mul
    (Real.tendsto_exp_atBot.comp (hi.const_mul_atTop_of_neg hneg))
  rw [mul_zero] at h
  let g := candidate t ht N ∣[(↑(4*N) : ℤ)] A
  have hc : Tendsto (fun z => ‖g z‖ ^ 24) atImInfty (𝓝 0) := by
    refine h.congr fun z => ?_
    dsimp only [Function.comp_apply,Pi.div_apply,g]
    rw [← norm_pow, power_slash, norm_mul, norm_div, norm_pow,
      mul_div_mul_comm, mul_pow, ← Real.exp_nat_mul, ← Real.exp_sub]
    rw [mul_mul_mul_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show 2*π*x*z.im - 2*π*y*z.im + ↑(8*N)*(2*π*w*z.im) +
        2*π*(y-x-↑(8*N)*w)*z.im = 0 by ring, Real.exp_zero, mul_one]
  have hr := hc.rpow_const (p := (↑(24:ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at hr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact hr.congr fun z => Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide : (24:ℕ) ≠ 0)

def cusp (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 144*t ≤ N) :
    CuspForm (↑(CongruenceSubgroup.Gamma1 (1152*t)) : Subgroup (GL (Fin 2) ℝ))
      (↑(4*N) : ℤ) where
  __ := candidateForm t ht N
  holo' := candidate_holo t ht N
  zero_at_cusps' hc := by
    let : NeZero (1152*t) := ⟨by positivity⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    exact vanishes t ht N hn γ

end Weber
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


lemma period (L : ℕ) : (1:ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  let T : SL(2, ℤ) := ⟨!![1,1;0,1],by simp [Matrix.det_fin_two]⟩
  refine ⟨T,(Gamma1_mem _ _).mpr (by simp [T]),?_⟩
  ext i j
  change (T i j : ℝ) = (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [T]



end EtaEight
end

noncomputable section
namespace Weber
open Filter Topology PowerSeries ModularForm EtaEight
open UpperHalfPlane Function Complex Matrix CongruenceSubgroup
open scoped MatrixGroups Real

lemma eta_scaled (n k : ℕ) (hn : 0 < n) (h : 24*k = n) (z : ℍ) :
    ModularForm.eta (dilate n hn z) = Periodic.qParam 1 z ^ k * euler n (Periodic.qParam 1 z) := by
  have hq : Periodic.qParam 1 ((n:ℂ)*z) = Periodic.qParam 1 z ^ n := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hp : (Periodic.qParam 24 ((n:ℂ)*z)) = Periodic.qParam 1 z ^ k := by
    subst n
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [dilate,ModularForm.eta,eta_q,hp,hq,euler]


lemma cleared (t : ℕ) (ht : 0 < t) (N : ℕ) (z : ℍ) :
    Periodic.qParam 1 z * candidate t ht N z * euler 48 (Periodic.qParam 1 z) =
      euler 24 (Periodic.qParam 1 z) * (Periodic.qParam 1 z ^ t * euler (24*t) (Periodic.qParam 1 z))^(8*N) := by
  have hu := ModularForm.eta_ne_zero (dilate 48 (by decide) z).im_pos
  change ModularForm.eta (dilate 48 (by decide) z) ≠ 0 at hu
  rw [eta_scaled 48 2 _ rfl] at hu
  have hq : Periodic.qParam 1 z ≠ 0 := Complex.exp_ne_zero _
  have he : euler 48 (Periodic.qParam 1 z) ≠ 0 := by intro h; simp [h] at hu
  have hr : ratio z = ModularForm.eta (dilate 24 (by decide) z) /
      ModularForm.eta (dilate 48 (by decide) z) := by rw [ratio_eq]; simp [dilate]
  rw [candidate,hr,f,eta_scaled 24 1 _ rfl,eta_scaled 48 2 _ rfl,
    eta_scaled (24*t) t _ rfl,← pow_mul,pow_one]
  field_simp

lemma identity (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 144*t ≤ N) :
    X * qExpansion 1 (cusp t ht N hn) * expand 48 (by decide) (pentagonalSeries ℂ) =
      expand 24 (by decide) (pentagonalSeries ℂ) *
        (X^t * expand (24*t) (by positivity) (pentagonalSeries ℂ))^(8*N) := by
  let F := cusp t ht N hn
  let G := cuspFunction 1 F
  have ha : AnalyticAt ℂ G 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero F one_pos (period _)
  have he : (fun q => q * G q * euler 48 q) =ᶠ[𝓝 (0:ℂ)]
      (fun q => euler 24 q * (q ^ t * euler (24*t) q)^(8*N)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with q hq
    by_cases hz : q = 0
    · have hN : N ≠ 0 := by omega
      simp [hz,zero_pow (show t ≠ 0 by positivity),zero_pow (show 8*N ≠ 0 by positivity)]
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hz
    have hc := cleared t ht N ⟨_,him⟩
    simpa only [G,cuspFunction,Periodic.cuspFunction_eq_of_nonzero 1 _ hz,
      Function.comp_apply,ofComplex_apply_of_im_pos him, Periodic.qParam_right_inv one_ne_zero hz]
      using! hc
  have hs : series (fun q => q * G q * euler 48 q) =
      series (fun q => euler 24 q * (q ^ t * euler (24*t) q)^(8*N)) := by
    ext n
    simp only [series,coeff_mk,he.iteratedDeriv_eq]
  have h3 := euler_analytic 24 (by decide)
  have h6 := euler_analytic 48 (by decide)
  have ht' := euler_analytic (24*t) (by positivity)
  have hid : AnalyticAt ℂ (fun q : ℂ => q) 0 := by fun_prop
  have hprod : AnalyticAt ℂ (fun q => q^t * euler (24*t) q) 0 :=
    (hid.pow _).mul ht'
  rw [series_mul (f := fun q => q * G q) (g := fun q => euler 48 q)
      (hid.mul ha) h6,series_mul hid ha,
    series_mul (f := fun q => euler 24 q) (g := fun q => (q^t * euler (24*t) q)^(8*N))
      h3 (hprod.pow _),series_pow hprod,
    series_mul (f := fun q => q^t) (g := fun q => euler (24*t) q)
      (hid.pow _) ht',series_pow hid,series_id,
    series_euler 48 (by decide),series_euler 24 (by decide),series_euler (24*t) (by positivity)] at hs
  exact hs

end Weber
end

/- Integrality and reduction modulo two. -/
noncomputable section
namespace Weber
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


def B (t : ℕ) (ht : 0 < t) (N : ℕ) : PowerSeries ℤ :=
  expand 24 (by decide) (pentagonalSeries ℤ) *
    (X^t * expand (24*t) (by positivity) (pentagonalSeries ℤ))^(8*N) *
    expand 48 (by decide) part

lemma complex_B (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 144*t ≤ N) :
    PowerSeries.map (Int.castRingHom ℂ) (B t ht N) =
      X * UpperHalfPlane.qExpansion 1 (cusp t ht N hn) := by
  have hc := congrArg (PowerSeries.map (Int.castRingHom ℂ)) cancel
  simp only [map_mul,map_one,map_pent] at hc
  simp only [B,map_mul (PowerSeries.map _),map_pow (PowerSeries.map _),map_expand,map_pent,map_X]
  rw [← identity t ht N hn,mul_assoc (X * _), ← map_mul,
    mul_comm (pentagonalSeries ℂ),hc,map_one,mul_one]


lemma integral (t : ℕ) (ht : 0 < t) (N : ℕ) (hn : 144*t ≤ N) :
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


lemma frob (u : PowerSeries (ZMod 2)) (k : ℕ) :
    expand (2^k) (by positivity) u = u^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ']
    rw [expand_mul 2 (by decide) _ (by positivity),square_expand,ih,
      ← pow_mul,mul_comm (2^k)]

lemma mod_B (t : ℕ) (ht : 0 < t) (N d : ℕ) (hd : 8*N=2^d) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (B t ht N) =
      X^(t*2^d) * expand 24 (by decide)
        (expand (t*2^d) (by positivity) (pentagonalSeries (ZMod 2)) *
          (mk fun m => (Nat.partitionNumber m : ZMod 2))) := by
  let P := PowerSeries.map (Int.castRingHom (ZMod 2)) part
  have hp : (mk fun m => (Nat.partitionNumber m : ZMod 2)) = P := by
    ext n; simp [P,part]
  have hc : P * pentagonalSeries (ZMod 2) = 1 := by
    simpa only [map_mul,map_one,map_pent] using
      congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) cancel
  have he : expand 24 (by decide) (pentagonalSeries (ZMod 2)) * expand 48 (by decide) P =
      expand 24 (by decide) P := by
    rw [expand_mul 24 (by decide) 2 (by decide),square_expand,
      ← map_mul,pow_two,← mul_assoc,mul_comm (pentagonalSeries (ZMod 2)) P,hc,one_mul]
  simp only [B,map_mul (PowerSeries.map _),map_pow (PowerSeries.map _),map_expand,map_pent,map_X]
  rw [hp,hd,mul_pow,map_mul (expand 24 _),← expand_mul]
  simp only [← mul_assoc 24 t, ← pow_mul]
  rw [expand_mul (24*t) (by positivity) _ (by positivity),frob,map_pow]
  unfold P at he ⊢
  rw [← he]
  ring

end Weber
open Weber PowerSeries
theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R2.H2 := by
  intro t ht
  let k := 144*t
  let N := 2^k
  let d := k+3
  have hn : 144*t ≤ N := Nat.le_of_lt Nat.lt_two_pow_self
  have hd : 8*N = 2^d := by unfold d N; rw [pow_add,mul_comm]; rfl
  have hw : (↑(4*N) : ℤ) = 2^(d-1) := by
    unfold d N
    rw [show k+3-1=k+2 by omega,pow_add]
    push_cast
    ring
  obtain ⟨b,hb,he⟩ := integral t ht N hn
  refine ⟨d,?_⟩
  rw [← hw]
  refine ⟨cusp t ht N hn,b,by positivity,by omega,?_,hb,?_⟩
  · intro z
    change candidate t ht N z = _
    rw [candidate,ratio_eq,EtaEight.f,← pow_mul,hd]
    simp [EtaEight.dilate]
    ring
  · intro n h
    rw [mod_B t ht N d hd] at he
    have hg := congrArg (coeff (24*n+t*2^d)) he
    have hm : 0 < t*2^d := by positivity
    rw [coeff_X_pow_mul,coeff_expand_mul,show 24*n+t*2^d=24*n+(t*2^d-1)+1 by omega,
      coeff_succ_X_mul,coeff_mk] at hg
    rw [← hg] at h
    have hnd := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
    rw [Int.odd_iff]
    norm_num at hnd
    omega
end
