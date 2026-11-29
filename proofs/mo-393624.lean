import OMAStatements.S_mo_393624
import Mathlib

open OMA.S_mo_393624

theorem OMA.solution : type_of% @OMA.S_mo_393624.main := by
  refine ⟨⟨9, 10, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro n hn a b c ha hb hc h
  have h' : a ^ n + b ^ n = c ^ n := by
    have : ((a ^ n + b ^ n : ℕ) : ℤ) = ((c ^ n : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne' h'
  · exact fermatLastTheoremFour a b c ha.ne' hb.ne' hc.ne' h'
