import OMAStatements.S_mo_331255
import Mathlib

namespace OMA.A_mo_331255

lemma cube_mod (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have h : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
      x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;>
    simp [pow_succ, Int.mul_emod, h]

end OMA.A_mo_331255

theorem OMA.solution : type_of% @OMA.S_mo_331255.main := by
  refine ⟨?_, by norm_num⟩
  intro n hn x y z h
  have h1 := OMA.A_mo_331255.cube_mod x
  have h2 := OMA.A_mo_331255.cube_mod y
  have h3 := OMA.A_mo_331255.cube_mod z
  omega
