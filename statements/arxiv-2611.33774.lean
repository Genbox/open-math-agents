import Mathlib

/-!
# An odd-degree matrix trace counterexample
Source: https://arxiv.org/abs/2611.33774, Introduction, footnote 2
Authors: Ravi Kumar, Raghu Meka
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The explicit two-by-two symmetric matrix example in the introduction is
formalized: at degree five the two traces are -123 and -138, respectively.
The integer matrices give the same values when regarded as complex Hermitian
matrices.
-/

namespace OMA.S_arxiv_2611_33774

def A : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 0]
def B : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; -1, -1]

theorem main :
  Matrix.trace ((A+B)^5) = -123 ∧
  (∑ l ∈ Finset.range 6, (Nat.choose 5 l : ℤ) * Matrix.trace (A^l * B^(5-l))) = -138 := by
  sorry

end OMA.S_arxiv_2611_33774