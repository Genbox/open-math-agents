import OMAStatements.S_arxiv_2610_09129
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_09129.main := by
  intro a b ha hb hab
  have hp : 0 < Nat.totient (a*b) := Nat.totient_pos.mpr (Nat.mul_pos ha hb)
  have hza : a ^ Nat.totient (a*b) ≡ 0 [MOD a] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self a hp.ne')
  have hzb : b ^ Nat.totient (a*b) ≡ 0 [MOD b] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self b hp.ne')
  have hba : b ^ Nat.totient (a*b) ≡ 1 [MOD a] := by
    have h := (Nat.ModEq.pow_totient hab.symm).pow (Nat.totient b)
    simpa [Nat.totient_mul hab, pow_mul] using h
  have hab' : a ^ Nat.totient (a*b) ≡ 1 [MOD b] := by
    have h := (Nat.ModEq.pow_totient hab).pow (Nat.totient a)
    rw [Nat.totient_mul hab, Nat.mul_comm (Nat.totient a) (Nat.totient b), pow_mul]
    simpa using h
  apply (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
  constructor
  · simpa using hza.add hba
  · simpa using hab'.add hzb