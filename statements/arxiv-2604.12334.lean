import Mathlib

/-!
# Trace of a partition-averaged kernel

Source: https://arxiv.org/abs/2604.12334, Lemma 4.1.
Authors: Ryan J.Y. Lim and Michael C.H. Choi.

The trace of the product of a finite kernel with the Gibbs kernel of a
partition equals the trace of the induced kernel on the partition. The
identity holds for arbitrary real weights and kernels.
-/

namespace OMA.S_arxiv_2604_12334

noncomputable def mass {X I : Type*} [Fintype X] [DecidableEq I]
    (block : X → I) (π : X → ℝ) (i : I) : ℝ :=
  ∑ x, if block x = i then π x else 0

noncomputable def gibbs {X I : Type*} [Fintype X] [DecidableEq I]
    (block : X → I) (π : X → ℝ) (x y : X) : ℝ :=
  if block x = block y then π y / mass block π (block x) else 0

noncomputable def projected {X I : Type*} [Fintype X] [DecidableEq I]
    (block : X → I) (π : X → ℝ) (P : X → X → ℝ) (i j : I) : ℝ :=
  (∑ x, if block x = i then ∑ y, if block y = j then π x * P x y else 0 else 0) /
    mass block π i

theorem main : ∀ {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (block : X → I) (π : X → ℝ) (P : X → X → ℝ),
    (∑ x, ∑ y, P x y * gibbs block π y x) =
      (∑ x, ∑ y, gibbs block π x y * P y x) ∧
    (∑ x, ∑ y, P x y * gibbs block π y x) =
      (∑ i, projected block π P i i) := by
  sorry

end OMA.S_arxiv_2604_12334