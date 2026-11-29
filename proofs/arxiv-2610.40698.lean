import OMAStatements.S_arxiv_2610_40698

open OMA.S_arxiv_2610_40698

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40698.main := by
  intro x a b ε ha h hε q hx
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq : x = (q.num : ℝ) / q.den := by
    rw [hx]
    exact Rat.cast_def q
  have hev : ∀ᶠ m in Filter.atTop, ε m < 1 / (q.den : ℝ) :=
    hε.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hev
  let z : ℤ := a m * q.num - b m * q.den
  have hz : z ≠ 0 := by
    intro hz
    have he : (a m : ℝ) * x - b m = 0 := by
      rw [hq]
      have hz' : (z : ℝ) = 0 := by exact_mod_cast hz
      dsimp [z] at hz'
      push_cast at hz'
      field_simp
      nlinarith
    have := (h m).1
    rw [he, abs_zero] at this
    exact lt_irrefl _ this
  have hz1 : (1:ℝ) ≤ |(z:ℝ)| := by
    have hi : (1:ℤ) ≤ |z| := Int.one_le_abs hz
    exact_mod_cast hi
  have hzform : (z:ℝ) = (q.den : ℝ) * ((a m : ℝ)*x - b m) := by
    rw [hq]
    dsimp [z]
    push_cast
    field_simp
  rw [hzform, abs_mul, abs_of_pos hd] at hz1
  have hm' := hm m (le_refl m)
  have := (h m).2
  have hm'' : ε m * (q.den : ℝ) < 1 := (lt_div_iff₀ hd).mp hm'
  nlinarith