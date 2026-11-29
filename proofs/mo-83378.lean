import OMAStatements.S_mo_83378
import Mathlib

open OMA.S_mo_83378

namespace OMA.Sol83378

def leg (p n : ℕ) : ℤ := if n % p = 0 then 0 else if n ^ (p / 2) % p = 1 then 1 else -1

lemma leg_eq (p : ℕ) [hp : Fact p.Prime] (h3 : 3 ≤ p) (n : ℕ) :
    legendreSym p (n : ℤ) = leg p n := by
  have hp1 : 1 < p := hp.out.one_lt
  have hE := legendreSym.eq_pow p (n : ℤ)
  by_cases hn : (n : ZMod p) = 0
  · have h0 : legendreSym p (n : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff]; simpa using hn
    have : n % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n p).1 hn)
    simp [leg, h0, this]
  · have hn' : ((n : ℤ) : ZMod p) ≠ 0 := by simpa using hn
    have hmod : n % p ≠ 0 := by
      intro h; apply hn; exact (ZMod.natCast_eq_zero_iff n p).2 (Nat.dvd_of_mod_eq_zero h)
    rcases legendreSym.eq_one_or_neg_one p hn' with h1 | h1
    · rw [h1]
      have h2 : ((n ^ (p / 2) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        push_cast; rw [h1] at hE; simpa using hE.symm
      have h3' := (ZMod.natCast_eq_natCast_iff' _ _ p).1 h2
      rw [Nat.mod_eq_of_lt hp1] at h3'
      simp [leg, hmod, h3']
    · rw [h1]
      have hne : n ^ (p / 2) % p ≠ 1 := by
        intro h
        have h2 : ((n ^ (p / 2) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          apply (ZMod.natCast_eq_natCast_iff' _ _ p).2
          rw [h, Nat.mod_eq_of_lt hp1]
        push_cast at h2
        rw [h1] at hE
        have : ((-1 : ℤ) : ZMod p) = 1 := by rw [hE]; exact_mod_cast h2
        have hf : Fact (2 < p) := ⟨by omega⟩
        have := ZMod.neg_one_ne_one (n := p)
        apply this
        simpa using ‹((-1 : ℤ) : ZMod p) = 1›
      simp [leg, hmod, hne]

lemma fin_check : ∀ p < 201, p.Prime → 3 ≤ p →
    ∃ t < p, p ≤ 36 * (∑ n ∈ Finset.range t, leg p (n + 1)) ^ 2 := by
  decide +kernel

end OMA.Sol83378

open OMA.Sol83378 in
theorem OMA.solution : type_of% @OMA.S_mo_83378.main := by
  intro p hp h3 h200
  obtain ⟨t, -, ht⟩ := fin_check p (by omega) hp.out h3
  refine ⟨t, ?_⟩
  have hs : ∑ n ∈ Finset.Icc 1 t, (legendreSym p (n : ℤ) : ℝ)
      = ((∑ n ∈ Finset.range t, leg p (n + 1) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun n => (leg p n : ℝ)) 0 t 1]
    simp only [zero_add]
    rw [show Finset.Ico 1 (t + 1) = Finset.Icc 1 t from rfl]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [leg_eq p h3 n]
  rw [hs]
  set S : ℤ := ∑ n ∈ Finset.range t, leg p (n + 1)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hS : (p : ℝ) ≤ 36 * (S : ℝ) ^ 2 := by exact_mod_cast ht
  have hSpos : 0 < |(S : ℝ)| := by
    rcases eq_or_ne (S : ℝ) 0 with h | h
    · rw [h] at hS; norm_num at hS; linarith
    · exact abs_pos.2 h
  have hpi := Real.pi_gt_three
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [div_lt_iff₀ h2pi]
  have hsq : Real.sqrt p ≤ 6 * |(S : ℝ)| := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_abs]; nlinarith
  nlinarith
