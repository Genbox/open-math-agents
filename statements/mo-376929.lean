import Mathlib

/-!
# The factor-counting sequence (OEIS A124056): the first 34 terms

Start with 1 and, at each step, append the number of entries already present in the
sequence which are divisors of the last one (the last entry itself included).
The question lists the beginning
1,1,2,3,3,4,4,5,3,5,4,6,7,3,6,9,7,4,7,5,5,6,10,8,8,9,8,10,9,9,10,10,11,3.

This statement formalizes only that displayed beginning: the 34-term list produced by
the stated construction (starting from [1] and applying the append step 33 times) equals
the list shown in the question. The open questions (every number appears, growth of the
maximum, densities) are not formalized.

Source: https://mathoverflow.net/questions/376929
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_376929

/-- Append the number of entries of `l` that divide the last entry of `l`. -/
def step (l : List ℕ) : List ℕ :=
  l ++ [l.countP (fun d => decide (d ∣ l.getLastD 1))]

/-- The first `n + 1` terms of the sequence. -/
def seqList (n : ℕ) : List ℕ := step^[n] [1]

theorem main :
    seqList 33 = [1, 1, 2, 3, 3, 4, 4, 5, 3, 5, 4, 6, 7, 3, 6, 9, 7, 4, 7, 5, 5, 6, 10, 8, 8,
      9, 8, 10, 9, 9, 10, 10, 11, 3] := by sorry

end OMA.S_mo_376929
