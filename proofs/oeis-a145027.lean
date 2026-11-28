import OMAStatements.S_oeis_a145027

namespace OMA.S_oeis_a145027

theorem solution_aux (a b : ℕ → ℤ)
    (a1 : a 1 = 2) (a2 : a 2 = 3) (a3 : a 3 = 4)
    (ha : ∀ n : ℕ, a (n + 4) = a (n + 3) + a (n + 2) + a (n + 1))
    (b4 : b 4 = 6) (b5 : b 5 = 11) (b6 : b 6 = 20) (b7 : b 7 = 36)
    (hb : ∀ n : ℕ, b (n + 8) = b (n + 7) + b (n + 6) + b (n + 5) - 2) :
    ∀ n : ℕ, a (n + 4) = b (n + 6) - b (n + 5) := by
  have b8 := hb 0
  have b9 := hb 1
  have key : ∀ n : ℕ, a (n + 4) = b (n + 6) - b (n + 5) ∧ a (n + 5) = b (n + 7) - b (n + 6) ∧
      a (n + 6) = b (n + 8) - b (n + 7) := by
    intro n
    induction n with
    | zero =>
      have e4 := ha 0
      have e5 := ha 1
      have e6 := ha 2
      norm_num at *
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have e := ha (k + 3)
      have f0 := hb k
      have f1 := hb (k + 1)
      refine ⟨by simpa using h2, by simpa using h3, ?_⟩
      show a (k + 7) = b (k + 9) - b (k + 8)
      have e' : a (k + 7) = a (k + 6) + a (k + 5) + a (k + 4) := by simpa using e
      have : b (k + 9) = b (k + 8) + b (k + 7) + b (k + 6) - 2 := by simpa using f1
      have : b (k + 8) = b (k + 7) + b (k + 6) + b (k + 5) - 2 := by simpa using f0
      linarith
  intro n
  exact (key n).1

end OMA.S_oeis_a145027

theorem OMA.solution : type_of% @OMA.S_oeis_a145027.main := by
  intro a b a1 a2 a3 ha b4 b5 b6 b7 hb
  exact OMA.S_oeis_a145027.solution_aux a b a1 a2 a3 ha b4 b5 b6 b7 hb
