import OMAStatements.S_wp_rendezvous_problem

open OMA.S_wp_rendezvous_problem

private theorem stepAgreement (a b x y : Bool) (h : a ≠ b) :
    (xor a x ≠ xor b y) ↔ x = y := by
  revert a b x y
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_wp_rendezvous_problem.main := by
  intro n
  refine ⟨?_,?_,?_⟩
  · intro p q
    constructor
    · intro h
      funext i
      have he := (stepAgreement _ _ _ _ (h i.val i.isLt.le)).mp
        (h (i.val+1) (by omega))
      simpa [flipAt,i.isLt] using he
    · rintro rfl t ht
      clear ht
      induction t with
      | zero => simp [location]
      | succ t ih =>
        simp only [location]
        exact (stepAgreement _ _ _ _ ih).mpr rfl
  · intro p hp
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
    have h' : (1 : ℝ) ≤ (2 : ℝ)^n * ∑ i, (p i)^2 := by
      simpa [hp, Plan, Fintype.card_fun] using h
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr (by simpa [mul_comm] using h')
  · let w : ℝ := 1 / (2 : ℝ)^n
    refine ⟨fun _ => w, fun _ => by positivity, ?_, ?_⟩
    · simp [w, Plan, ne_of_gt (show 0 < (2 : ℝ)^n by positivity)]
    · simp only [Finset.sum_const, Finset.card_univ, Plan, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      dsimp [w]
      field_simp