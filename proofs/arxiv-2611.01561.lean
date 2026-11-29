import OMAStatements.S_arxiv_2611_01561
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_01561

private def BalancedProducts (u : ℕ → ℝ) : Prop :=
  ∀ a b c d : ℕ, a ≤ b → b ≤ d → a ≤ c → c ≤ d → a + d = b + c →
    u a * u d ≤ u b * u c

private theorem compress {u : ℕ → ℝ} (hn : ∀ k, 0 ≤ u k)
    (hl : ∀ k, u k * u (k+2) ≤ u (k+1)^2)
    (hi : ∀ a b c : ℕ, a ≤ b → b ≤ c → 0 < u a → 0 < u c → 0 < u b)
    {a d : ℕ} (had : a + 2 ≤ d) : u a * u d ≤ u (a + 1) * u (d - 1) := by
  by_cases ha : 0 < u a
  · by_cases hd : 0 < u d
    · have hpos (k : ℕ) (hk₁ : a ≤ k) (hk₂ : k ≤ d) : 0 < u k := hi a k d hk₁ hk₂ ha hd
      let r (j : ℕ) := u (j+1) / u j
      have hr : ∀ j, a ≤ j → j < d → r j ≤ r a := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => intro; exact le_rfl
        | succ j hj ih =>
          intro hjd
          apply le_trans _ (ih (by omega))
          apply (div_le_div_iff₀ (hpos (j+1) (by omega) (by omega))
            (hpos j hj (by omega))).2
          simpa [pow_two, mul_comm] using hl j
      have h := hr (d-1) (by omega) (by omega)
      have h' := (div_le_div_iff₀ (hpos (d-1) (by omega) (by omega)) ha).1 h
      rw [show d - 1 + 1 = d by omega, mul_comm (u d), mul_comm (u (a+1))] at h'
      simpa [mul_comm] using h'
    · rw [le_antisymm (le_of_not_gt hd) (hn d), mul_zero]
      exact mul_nonneg (hn _) (hn _)
  · rw [le_antisymm (le_of_not_gt ha) (hn a), zero_mul]
    exact mul_nonneg (hn _) (hn _)

private theorem balanced_of_logConcave {u : ℕ → ℝ} (hn : ∀ k, 0 ≤ u k)
    (hl : ∀ k, u k * u (k+2) ≤ u (k+1)^2)
    (hi : ∀ a b c : ℕ, a ≤ b → b ≤ c → 0 < u a → 0 < u c → 0 < u b) :
    BalancedProducts u := by
  have hh (t : ℕ) : ∀ a g : ℕ, u a * u (a + 2*t + g) ≤ u (a+t) * u (a+t+g) := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro a g
      calc
        _ ≤ u (a+1) * u ((a+1)+2*t+g) := by
          rw [show (a+1)+2*t+g = a+2*(t+1)+g-1 by omega]
          exact compress hn hl hi (by omega)
        _ ≤ u ((a+1)+t) * u ((a+1)+t+g) := ih (a+1) g
        _ = _ := by simp only [show a+1+t = a+(t+1) by omega]
  intro a b c d hab hbd hac hcd he
  obtain h | h := le_total b c
  · have hh' := hh (b-a) a (c-b)
    simpa only [show a+2*(b-a)+(c-b)=d by omega,show a+(b-a)=b by omega,
      show b+(c-b)=c by omega] using hh'
  · have hh' := hh (c-a) a (b-c)
    simpa only [show a+2*(c-a)+(b-c)=d by omega,show a+(c-a)=c by omega,
      show c+(b-c)=b by omega,mul_comm (u c)] using hh'

private theorem balanced_adjacent {u : ℕ → ℝ} (h : BalancedProducts u) :
    BalancedProducts (fun k => u k + u (k+1)) := by
  intro a b c d hab hbd hac hcd he
  by_cases hb : a = b
  · have hc : c = d := by omega
    simp [hb,hc]
  by_cases hc : a = c
  · have hb' : b = d := by omega
    simp [hc,hb',mul_comm]
  have h₁ := h a b c d hab hbd hac hcd he
  have h₂ := h a b (c+1) (d+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₃ := h (a+1) (b+1) c d (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₄ := h (a+1) (b+1) (c+1) (d+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [add_mul,mul_add]
  linarith

private theorem shiftedBinomial_succ (u : ℕ → ℝ) (l i : ℕ) :
    shiftedBinomial u (l+1) i = shiftedBinomial u l i + shiftedBinomial u l (i+1) := by
  unfold shiftedBinomial
  rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hA : (∑ j ∈ Finset.range (l+1), (l.choose (j+1) : ℝ) * u (i+(j+1))) =
      ∑ j ∈ Finset.range l, (l.choose (j+1) : ℝ) * u (i+(j+1)) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : l < l + 1)]
    simp
  have hB : (∑ j ∈ Finset.range (l+1), (l.choose j : ℝ) * u (i+(j+1))) =
      ∑ j ∈ Finset.range (l+1), (l.choose j : ℝ) * u (i+1+j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i + (j+1) = i + 1 + j by omega]
  rw [hA, hB, Finset.sum_range_succ' (f := fun h => (l.choose h : ℝ) * u (i+h))]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01561.main := by
  intro u _ hn hl hi i j l h_i _
  have hbal : ∀ m, BalancedProducts (shiftedBinomial u m) := by
    intro m
    induction m with
    | zero =>
      rw [show shiftedBinomial u 0 = u by funext j; simp [shiftedBinomial]]
      exact balanced_of_logConcave hn hl hi
    | succ m ih =>
      rw [show shiftedBinomial u (m+1) = fun j =>
        shiftedBinomial u m j + shiftedBinomial u m (j+1) by
          funext j
          exact shiftedBinomial_succ _ _ _]
      exact balanced_adjacent ih
  have h₁ := hbal l 0 i j (i+j) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₂ := hbal l 1 i (j+1) (i+j) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [shiftedBinomial_succ, shiftedBinomial_succ]
  simp only [zero_add, add_mul,mul_add]
  linarith