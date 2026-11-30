import Mathlib

/-!
# Longest-edge bisection may produce degenerating simplices in higher dimensions

Source: https://arxiv.org/abs/2611.37122, Theorem 2.1 (Korotov, Krizek, 2026)
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For `d ≥ 3` and `0 < a < 1` the paper puts `e₁,…,e_d` for the canonical basis and
`A = a e₃`, `B = 0`, `C = √a e₁`, `D = (√a/2) e₁ + (√(7a)/2) e₂`, `N = D/2`,
`X_j = N + a e_j` (`4 ≤ j ≤ d`), `M = (A+D)/2`, `Z_j = (C+X_j)/2`, and
`E_d(a) = conv {A, B, C, D, X₄,…,X_d}`. Theorem 2.1: the word `AD, BD, CX₄, …, CX_d` of
classical longest-edge bisections (take the child containing `D`, then `B`, then `C`, …) is
admissible, and its result `conv {M, N, B, C, Z₄,…,Z_d}` is congruent to `E_d(a/2)`.

Covered here: the cases `d = 3` (the tetrahedron, word `AD, BD`) and `d = 4` (one transverse
vertex, word `AD, BD, CX₄`), with the points defined for every `d` (coordinates are 0-indexed
in Lean: `e₁` is coordinate `0`). For each of the successive simplices the statement says which
edges are exactly the longest ones (squared Euclidean length `sqd`, `Edges` below), and that the
final simplex has, vertex by vertex under the relabelling `A' = M, B' = N, C' = B, D' = C`,
`X₄' = Z₄`, the same squared-distance matrix as `E_d(a/2)`. Two simplices with equal
distance matrices (in this vertex order) are congruent. The general `d` case (induction over
the transverse vertices) and the later sections (volume, angles) are not formalized.
-/

namespace OMA.S_arxiv_2611_37122

open Finset

/-- Squared Euclidean distance in `ℝ^d`. -/
def sqd {d : ℕ} (p q : Fin d → ℝ) : ℝ := ∑ i, (p i - q i) ^ 2

/-- `A = a e₃`. -/
noncomputable def ptA (d : ℕ) (a : ℝ) : Fin d → ℝ := fun i => if i.val = 2 then a else 0
/-- `B = 0`. -/
noncomputable def ptB (d : ℕ) (_a : ℝ) : Fin d → ℝ := fun _ => 0
/-- `C = √a e₁`. -/
noncomputable def ptC (d : ℕ) (a : ℝ) : Fin d → ℝ := fun i => if i.val = 0 then Real.sqrt a else 0
/-- `D = (√a/2) e₁ + (√(7a)/2) e₂`. -/
noncomputable def ptD (d : ℕ) (a : ℝ) : Fin d → ℝ := fun i =>
  if i.val = 0 then Real.sqrt a / 2 else if i.val = 1 then Real.sqrt (7 * a) / 2 else 0
/-- `N = (B + D)/2`. -/
noncomputable def ptN (d : ℕ) (a : ℝ) : Fin d → ℝ := fun i => (ptB d a i + ptD d a i) / 2
/-- `M = (A + D)/2`. -/
noncomputable def ptM (d : ℕ) (a : ℝ) : Fin d → ℝ := fun i => (ptA d a i + ptD d a i) / 2
/-- `X_j = N + a e_j`, with `j` a 0-indexed coordinate (`j = 3` is the paper's `X₄`). -/
noncomputable def ptX (d : ℕ) (a : ℝ) (j : ℕ) : Fin d → ℝ := fun i =>
  ptN d a i + (if i.val = j then a else 0)
/-- `Z_j = (C + X_j)/2`. -/
noncomputable def ptZ (d : ℕ) (a : ℝ) (j : ℕ) : Fin d → ℝ := fun i =>
  (ptC d a i + ptX d a j i) / 2

/-- The simplex `E₃(a) = conv {A, B, C, D}` in `ℝ³` (vertices in this order). -/
noncomputable def E3 (a : ℝ) : Fin 4 → (Fin 3 → ℝ) :=
  ![ptA 3 a, ptB 3 a, ptC 3 a, ptD 3 a]

/-- The simplex `E₄(a) = conv {A, B, C, D, X₄}` in `ℝ⁴` (vertices in this order). -/
noncomputable def E4 (a : ℝ) : Fin 5 → (Fin 4 → ℝ) :=
  ![ptA 4 a, ptB 4 a, ptC 4 a, ptD 4 a, ptX 4 a 3]

/-- The longest edges of the simplex with vertices `T 0, …, T (n-1)` are exactly the edges
`{i, j}`, `i < j`, in the finset `E`: all those edges have equal squared length `L`, every
other edge is strictly shorter. -/
def Edges {n d : ℕ} (T : Fin n → Fin d → ℝ) (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ L : ℝ, (∀ k l, k < l → sqd (T k) (T l) ≤ L) ∧
    ∀ k l, k < l → (sqd (T k) (T l) = L ↔ (k, l) ∈ E)

/-- Equal squared-distance matrices, vertex by vertex. -/
def SameShape {n d d' : ℕ} (T : Fin n → Fin d → ℝ) (T' : Fin n → Fin d' → ℝ) : Prop :=
  ∀ k l, sqd (T k) (T l) = sqd (T' k) (T' l)

/-- Theorem 2.1 of arXiv:2611.37122 for `d = 3` (word `AD, BD`) and `d = 4`
(word `AD, BD, CX₄`), for every `0 < a < 1`. -/
theorem main :
    (∀ a : ℝ, 0 < a → a < 1 →
      Edges (E3 a) {(0, 3)} ∧
      Edges ![ptM 3 a, ptB 3 a, ptC 3 a, ptD 3 a] {(1, 3), (2, 3)} ∧
      SameShape ![ptM 3 a, ptN 3 a, ptB 3 a, ptC 3 a] (E3 (a / 2))) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      Edges (E4 a) {(0, 3)} ∧
      Edges ![ptM 4 a, ptB 4 a, ptC 4 a, ptD 4 a, ptX 4 a 3] {(1, 3), (2, 3)} ∧
      Edges ![ptM 4 a, ptN 4 a, ptB 4 a, ptC 4 a, ptX 4 a 3] {(3, 4)} ∧
      SameShape ![ptM 4 a, ptN 4 a, ptB 4 a, ptC 4 a, ptZ 4 a 3] (E4 (a / 2))) := by
  sorry

end OMA.S_arxiv_2611_37122
