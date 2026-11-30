import Mathlib

/-!
The spherical maximal operator on the path graph with three vertices.

Source: https://arxiv.org/abs/2611.31818 (Shengzhe Lu, Qizhen Shen, Fayou Zhao, "Sharp inequalities
for fractional spherical maximal operators on finite graphs"), Theorem 4.1 (iv).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For a finite connected graph `G` the spherical maximal operator is
`M f (x) = sup_{r ≥ 0} |S(x,r)|^(-1) ∑_{v ∈ S(x,r)} |f v|`, where `S(x,r) = {v : d_G(v,x) = r}`
(empty spheres contribute `0`, as in the paper's convention). Theorem 4.1 (iv) states that for the
path `P_3` one has `‖M‖_{ℓ^p → ℓ^p} = 3^(1/p)` for every `0 < p < ∞`.

Formalized: the path `P_n` on `Fin n` with `d(i,j) = |i - j|` (`Nat.dist`), the operator `M`
(`pathM`), and, for `n = 3` and every real `p > 0`, the statement that `3^(1/p)` is the greatest
value of `‖M f‖_p / ‖f‖_p` over functions `f` with `‖f‖_p ≠ 0` (i.e. it is the `ℓ^p → ℓ^p`
operator norm and is attained). Not covered: parts (i)-(iii) of Theorem 4.1, other `n`, and the
fractional operators `M_α` with `α > 0`.
-/

namespace OMA.S_arxiv_2611_31818

/-- Sphere of radius `r` about `v` in the path graph on `Fin n`. -/
def pathSphere (n : ℕ) (v : Fin n) (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun w => Nat.dist (v : ℕ) (w : ℕ) = r)

/-- Spherical maximal operator on the path `P_n` (empty spheres contribute `0`). -/
noncomputable def pathM (n : ℕ) (f : Fin n → ℝ) (v : Fin n) : ℝ :=
  ⨆ r : Fin n, (∑ w ∈ pathSphere n v r, |f w|) / ((pathSphere n v r).card : ℝ)

/-- The `ℓ^p` quasi-norm on `Fin n → ℝ`. -/
noncomputable def lpNorm (p : ℝ) {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  (∑ v, |f v| ^ p) ^ (1 / p)

theorem main : ∀ p : ℝ, 0 < p →
    IsGreatest {t : ℝ | ∃ f : Fin 3 → ℝ, lpNorm p f ≠ 0 ∧ t = lpNorm p (pathM 3 f) / lpNorm p f}
      ((3 : ℝ) ^ (1 / p)) := by
  sorry

end OMA.S_arxiv_2611_31818
