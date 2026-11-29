import OMAStatements.S_wp_problems_in_latin_squares_open_questions_concerning_latin_squares

open OMA.S_wp_problems_in_latin_squares_open_questions_concerning_latin_squares

private theorem equivAsCast (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply Fin.ext
    exact (Nat.mod_eq_of_lt i.isLt).symm

private theorem sumCyclic (n : ℕ) [NeZero n] :
    (∑ i : ZMod n, i) = ((n*(n-1)/2 : ℕ) : ZMod n) := by
  calc
    _ = ∑ i : Fin n, ZMod.finEquiv n i :=
      (Equiv.sum_comp (ZMod.finEquiv n).toEquiv id).symm
    _ = _ := by
      simp only [equivAsCast, ← Nat.cast_sum]
      congr 1
      simpa using (Fin.sum_univ_eq_sum_range (fun x : ℕ => x) n).trans (Finset.sum_range_id n)

theorem OMA.solution : type_of% @OMA.S_wp_problems_in_latin_squares_open_questions_concerning_latin_squares.main := by
  intro k
  constructor
  · let n := 2*k+1
    have hz : (2 : ZMod n)*(k : ZMod n)+1 = 0 := by
      have he := ZMod.natCast_self n
      change ((2*k+1 : ℕ) : ZMod n) = 0 at he
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at he
      exact he
    let u : ZMod n := (k : ZMod n)+1
    have hu : (2 : ZMod n)*u = 1 := by dsimp [u]; linear_combination hz
    let σ : Equiv.Perm (ZMod n) :=
      ⟨fun x => 2*x, fun x => u*x,
        fun x => by calc u*(2*x) = (2*u)*x := by ring
                         _ = x := by rw [hu,one_mul],
        fun x => by change 2*(u*x)=x; rw [← mul_assoc,hu,one_mul]⟩
    exact ⟨Equiv.refl _, σ, fun i => by dsimp [σ]; ring⟩
  · intro hk
    let n := 2*k
    let _ : NeZero n := ⟨by dsimp [n]; omega⟩
    rintro ⟨c,s,hcs⟩
    have hS : (∑ x : ZMod n, x) = 0 := by
      have h₁ := Equiv.sum_comp s (id : ZMod n → ZMod n)
      have h₂ := Equiv.sum_comp c (id : ZMod n → ZMod n)
      simp only [id_eq] at h₁ h₂
      simp only [hcs, Finset.sum_add_distrib, h₂] at h₁
      exact add_left_cancel (b := (∑ x : ZMod n, x)) (c := 0) (h₁.trans (add_zero _).symm)
    have hn : n*(n-1)/2 = k*(n-1) := by
      rw [show n*(n-1) = (k*(n-1))*2 by dsimp [n]; ring, Nat.mul_div_cancel _ (by decide)]
    rw [sumCyclic n, hn, Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by dsimp [n]; omega),
      ZMod.natCast_self, Nat.cast_one, zero_sub, mul_neg, mul_one, neg_eq_zero] at hS
    have hval := congrArg ZMod.val hS
    rw [ZMod.val_natCast_of_lt (show k < n by dsimp [n]; omega), ZMod.val_zero] at hval
    omega