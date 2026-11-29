import OMAStatements.S_mo_440747
import Mathlib

namespace OMA.P440747

open OMA.S_mo_440747

def L : List ℕ := [1, 3, 7, 9, 15, 19, 21, 27, 31, 39, 43, 45, 49, 55, 57, 63, 79,
      81, 87, 91, 93, 99]

lemma cl1 : L.all (fun x => decide (2 * x + 1 < 100 → 2 * x + 1 ∈ L)) = true := by decide +kernel
lemma cl2 : L.all (fun x => L.all (fun y => decide (x * y < 100 → x * y ∈ L))) = true := by decide +kernel

lemma upper {m : ℕ} (h : ExtMersenne m) : 1 ≤ m ∧ (100 ≤ m ∨ m ∈ L) := by
  induction h with
  | one => exact ⟨le_refl _, Or.inr (by decide)⟩
  | @succ x hx ih =>
    refine ⟨by omega, ?_⟩
    rcases ih.2 with h | h
    · exact Or.inl (by omega)
    · by_cases h' : 2 * x + 1 < 100
      · have t := List.all_eq_true.mp cl1 x h
        exact Or.inr (of_decide_eq_true t h')
      · exact Or.inl (by omega)
  | @mul x y hx hy ihx ihy =>
    obtain ⟨hx1, hx2⟩ := ihx
    obtain ⟨hy1, hy2⟩ := ihy
    refine ⟨Nat.mul_pos hx1 hy1, ?_⟩
    by_cases h' : x * y < 100
    · rcases hx2 with h | h
      · exfalso; nlinarith
      · rcases hy2 with h2 | h2
        · exfalso; nlinarith
        · have := List.all_eq_true.mp (List.all_eq_true.mp cl2 x h) y h2
          exact Or.inr (of_decide_eq_true this h')
    · exact Or.inl (by omega)

lemma lower : ∀ m ∈ L, ExtMersenne m := by
  have e1 : ExtMersenne 1 := .one
  have e3 : ExtMersenne 3 := .succ e1
  have e7 : ExtMersenne 7 := .succ e3
  have e15 : ExtMersenne 15 := .succ e7
  have e31 : ExtMersenne 31 := .succ e15
  have e63 : ExtMersenne 63 := .succ e31
  have e9 : ExtMersenne 9 := by simpa using ExtMersenne.mul e3 e3
  have e19 : ExtMersenne 19 := .succ e9
  have e39 : ExtMersenne 39 := .succ e19
  have e79 : ExtMersenne 79 := .succ e39
  have e21 : ExtMersenne 21 := by simpa using ExtMersenne.mul e3 e7
  have e43 : ExtMersenne 43 := .succ e21
  have e27 : ExtMersenne 27 := by simpa using ExtMersenne.mul e3 e9
  have e55 : ExtMersenne 55 := .succ e27
  have e45 : ExtMersenne 45 := by simpa using ExtMersenne.mul e3 e15
  have e91 : ExtMersenne 91 := .succ e45
  have e49 : ExtMersenne 49 := by simpa using ExtMersenne.mul e7 e7
  have e99 : ExtMersenne 99 := .succ e49
  have e57 : ExtMersenne 57 := by simpa using ExtMersenne.mul e3 e19
  have e81 : ExtMersenne 81 := by simpa using ExtMersenne.mul e9 e9
  have e87 : ExtMersenne 87 := .succ e43
  have e93 : ExtMersenne 93 := by simpa using ExtMersenne.mul e3 e31
  intro m hm
  simp [L] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

end OMA.P440747

open OMA.P440747 in
theorem OMA.solution : type_of% @OMA.S_mo_440747.main := by
  intro m hm
  constructor
  · intro h
    rcases (upper h).2 with h' | h'
    · omega
    · exact h'
  · intro h
    exact lower m h
