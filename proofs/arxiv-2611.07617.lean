import OMAStatements.S_arxiv_2611_07617
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_07617

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_07617.main := by
  intro n hn
  change Nat.Coprime n (primePowerComplements n)
  by_contra h
  obtain ⟨p,hp,hpn,hs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩
  have hothers : p ∣ ∑ q ∈ n.primeFactors.erase p, ordCompl[q] n := by
    apply Finset.dvd_sum
    intro q hq
    have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    rw [hp.dvd_iff_one_le_factorization (Nat.ordCompl_pos q hn.ne').ne',
      Nat.factorization_ordCompl, Finsupp.erase_ne hpq,
      ← hp.dvd_iff_one_le_factorization hn.ne']
    exact hpn
  rw [primePowerComplements, ← Finset.sum_erase_add _ _ hmem] at hs
  have hsub := Nat.dvd_sub hs hothers
  exact Nat.not_dvd_ordCompl hp hn.ne' (by simpa [Nat.add_sub_cancel_left] using hsub)