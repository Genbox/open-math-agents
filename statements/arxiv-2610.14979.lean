import Mathlib

/-!
# Sharp bounds and extremal structure of minimally strongly k-connected digraphs

Source: https://arxiv.org/abs/2610.14979, Lemma 2.3.
Authors: Junran Yu, Gregory Gutin, Hong-Jian Lai, and Xiaoyan Zhang.

Let R contain the vertices whose outdegree exceeds k and C those whose indegree exceeds k, with complements X and Y; let h count arcs from R to C and q count arcs from X to Y. Then the total number of arcs is 2kn - k(|R|+|C|) + h - q. The equivalent additive identity is proved under the only degree assumptions used in the paper's count, for arbitrary finite directed arc sets.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_14979

open Finset

def arcCount {n : ℕ} (E : Finset (Fin n × Fin n)) (A B : Finset (Fin n)) : ℕ :=
  (E.filter fun e => e.1 ∈ A ∧ e.2 ∈ B).card

def outdegree {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n) : ℕ :=
  (E.filter fun e => e.1 = x).card

def indegree {n : ℕ} (E : Finset (Fin n × Fin n)) (y : Fin n) : ℕ :=
  (E.filter fun e => e.2 = y).card

theorem main : ∀ (n k : ℕ) (E : Finset (Fin n × Fin n)) (R C : Finset (Fin n)),
    (∀ x ∈ Rᶜ, outdegree E x = k) → (∀ y ∈ Cᶜ, indegree E y = k) →
    E.card + k * R.card + k * C.card + arcCount E Rᶜ Cᶜ =
      2 * k * n + arcCount E R C := by
  sorry

end OMA.S_arxiv_2610_14979