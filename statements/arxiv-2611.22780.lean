import Mathlib

/-!
# Heap-type permutation generation with a prescribed final arrangement

Source: https://arxiv.org/abs/2611.22780, Lemma 17.
Author: Luís M. S. Russo.

For distinct points, the product of swaps along a path is the cycle in that order. The formalization spells out the action on each point of the cycle and on all other points.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_22780

def pathProduct {α : Type} [DecidableEq α] (l : List α) : Equiv.Perm α :=
  (List.zipWith Equiv.swap l l.tail).prod

theorem main : ∀ (α : Type) [DecidableEq α] (l : List α), l.Nodup →
    (∀ (i : ℕ) (h : i < l.length),
      pathProduct l l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_le i |>.trans_lt h))) ∧
    (∀ x, x ∉ l → pathProduct l x = x) := by
  sorry

end OMA.S_arxiv_2611_22780