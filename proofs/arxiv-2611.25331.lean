import OMAStatements.S_arxiv_2611_25331
import Mathlib

open OMA.S_arxiv_2611_25331

private def oddCount (p : List ℕ) : ℕ := (p.map (fun x => x % 2)).sum

private lemma parity (p : List ℕ) : p.sum % 2 = oddCount p % 2 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [oddCount, List.map_cons, List.sum_cons]
    unfold oddCount at ih
    omega

private lemma left_count (p : List ℕ) : oddCount (left p) = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change (2 * x) % 2 + oddCount (left p) = 0
    omega

private lemma left_weight (p : List ℕ) : (left p).sum = 2 * p.sum := by
  simpa [left] using List.sum_map_mul_left p (id : ℕ → ℕ) 2

private lemma bump (p : List ℕ) :
    oddCount (incrementOdd p) = oddCount p ∧
      (incrementOdd p).sum = p.sum + 2 * oddCount p := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons x p ih =>
    by_cases h : x % 2 = 1
    · change _ = x % 2 + oddCount p ∧ _ = x + p.sum + 2 * (x % 2 + oddCount p)
      simp only [incrementOdd, List.map_cons, List.sum_cons, if_pos h]
      change (x + 2) % 2 + oddCount (incrementOdd p) = x % 2 + oddCount p ∧
        x + 2 + (incrementOdd p).sum = x + p.sum + 2 * (x % 2 + oddCount p)
      rw [ih.1, ih.2]
      omega
    · change _ = x % 2 + oddCount p ∧ _ = x + p.sum + 2 * (x % 2 + oddCount p)
      simp only [incrementOdd, List.map_cons, List.sum_cons, if_neg h]
      change x % 2 + oddCount (incrementOdd p) = x % 2 + oddCount p ∧
        x + (incrementOdd p).sum = x + p.sum + 2 * (x % 2 + oddCount p)
      rw [ih.1, ih.2]
      omega

private lemma right_spec (p : List ℕ) (hp : oddCount p ≤ 1) :
    oddCount (right p) = 1 ∧ (right p).sum = p.sum + 1 + oddCount p := by
  have he := parity p
  by_cases h : p.sum % 2 = 0
  · have hz : oddCount p = 0 := by omega
    rw [right, if_pos h]
    change 1 + oddCount p = 1 ∧ 1 + p.sum = p.sum + 1 + oddCount p
    omega
  · have ho : oddCount p = 1 := by omega
    rw [right, if_neg h, (bump p).1, (bump p).2, ho]
    exact ⟨rfl, by ring⟩

private lemma level_valid (d : ℕ) : ∀ p ∈ level d, oddCount p ≤ 1 := by
  induction d with
  | zero =>
    intro p hp
    have h : p = [1] := by simpa [level] using hp
    simp [h, oddCount]
  | succ d ih =>
    intro p hp
    simp only [level, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [left_count]
      omega
    · rw [(right_spec q (ih q hq)).1]

private lemma level_length (d : ℕ) : (level d).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [level, List.length_append, List.length_map, List.length_map, ih, pow_succ]
    omega

private lemma list_count (ps : List (List ℕ)) (hv : ∀ p ∈ ps, oddCount p ≤ 1) :
    (ps.map (oddCount ∘ left)).sum + (ps.map (oddCount ∘ right)).sum = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
    have h₁ := left_count p
    have h₂ := (right_spec p (hv p (by simp))).1
    have h₃ := ih (fun q hq => hv q (by simp [hq]))
    omega

private lemma list_weights (ps : List (List ℕ)) (hv : ∀ p ∈ ps, oddCount p ≤ 1) :
    (ps.map (List.sum ∘ left)).sum + (ps.map (List.sum ∘ right)).sum =
      3 * (ps.map List.sum).sum + ps.length + (ps.map oddCount).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
    have h₁ := left_weight p
    have h₂ := (right_spec p (hv p (by simp))).2
    have h₃ := ih (fun q hq => hv q (by simp [hq]))
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25331.main := by
  intro d hd
  have step (m : ℕ) : totalWeight (m + 2) =
      3 * totalWeight (m + 1) + 2 ^ (m + 1) + 2 ^ m := by
    unfold totalWeight
    conv_lhs => rw [level, List.map_append, List.sum_append, List.map_map, List.map_map]
    rw [list_weights _ (level_valid _), level_length]
    congr 1
    rw [level, List.map_append, List.sum_append, List.map_map, List.map_map,
      list_count _ (level_valid _), level_length]
  have formula (m : ℕ) : totalWeight (m + 1) + 3 * 2 ^ m = 8 * 3 ^ m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show m.succ + 1 = m + 2 by omega, step, pow_succ 2 m, pow_succ 3 m]
      omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have h : totalWeight m.succ + 3 * 2 ^ m = 8 * 3 ^ m := formula m
  constructor
  · simp only [Nat.succ_sub_one]
    omega
  · have hcast : (totalWeight (m + 1) : ℚ) + 3 * 2 ^ m = 8 * 3 ^ m := by exact_mod_cast h
    rw [averageWeight, level_length, Nat.cast_pow, Nat.cast_ofNat, Nat.succ_sub_one,
      eq_sub_of_add_eq hcast, pow_succ (2 : ℚ) m, sub_div, div_pow]
    have hn : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have h₁ : (8 * (3 : ℚ) ^ m) / ((2 : ℚ) ^ m * 2) = 4 * ((3 : ℚ) ^ m / 2 ^ m) := by
      field_simp [hn]
      ring
    have h₂ : (3 * (2 : ℚ) ^ m) / ((2 : ℚ) ^ m * 2) = 3 / 2 := by field_simp [hn]
    rw [h₁, h₂]