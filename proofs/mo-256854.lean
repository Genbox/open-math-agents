import OMAStatements.S_mo_256854
open OMA.S_mo_256854

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y h
  let t : ℤ := 9*x^5 - 54*x^3 + 2*x^2 - 27*x
  have hs : (3*y)^2 = (t:ℚ) := by dsimp [t]; push_cast; nlinarith [h]
  have hi : IsIntegral ℤ ((3*y)^2) := by rw [hs]; exact isIntegral_intCast t
  obtain ⟨z,hz⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ) (A := ℚ) (by decide : 0 < 2) hi
  change (z:ℚ) = 3*y at hz
  have hz2 : z^2 = t := by
    have he : (z:ℚ)^2 = (t:ℚ) := by rw [← hs, hz]
    exact_mod_cast he
  have hzmod : (z : ZMod 3)^2 = 2*(x : ZMod 3)^2 := by
    have he := congrArg (fun k : ℤ => (k : ZMod 3)) hz2
    dsimp [t] at he
    push_cast at he
    have h9 : (9:ZMod 3) = 0 := by decide
    have h54 : (54:ZMod 3) = 0 := by decide
    have h27 : (27:ZMod 3) = 0 := by decide
    simp only [h9, h54, h27, zero_mul, zero_sub, neg_zero, zero_add, sub_zero] at he
    exact he
  have hzero : (x : ZMod 3) = 0 := by
    have hc : ∀ a b : ZMod 3, b^2=2*a^2 → a=0 := by decide +kernel
    exact hc x z hzmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hzero