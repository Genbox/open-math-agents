import Mathlib

/-!
Loopless SVRG: snapshot survival and the one-dimensional quadratic example.

Source: https://arxiv.org/abs/2611.32751 (Alina Lodhi, "Variance Reduction Note 5: The
Convergence of Loopless SVRG"), Section 2 (equation (5) and the worked example) and
Section 3 (equations (6) and (7)).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

What is formalized (three exact claims of the paper, all in one statement):

1. Snapshot survival, equations (6)-(7). If `S t` is the (expected) snapshot gap and `h t`
   the (expected) iterate gap, and `S (t+1) = (1-p) S t + p h t` (equation (6), after taking
   expectations; the refresh probability is `p`), then
   `S t = (1-p)^t h 0-type initial term + p * sum_{j<t} (1-p)^(t-1-j) h j`,
   and the weights sum to one. The recursion is taken as the hypothesis (it is the
   expectation of the coin step, which the paper derives by conditioning); the claim proved is
   the closed expansion (7) and the weight identity.
2. The variance identity (5) on the two-component quadratic `f_+(x) = (a+s)x^2/2 + b x`,
   `f_-(x) = (a-s)x^2/2 - b x` (equally likely components, average `a x^2/2`): the
   loopless SVRG direction is `v = F'(w) + f_i'(x) - f_i'(w)` with `F'(w) = a w`, and
   the conditional variance of `v - a x` is `s^2 (x-w)^2` for every `b`.
3. The numerical example: `a = 2, s = 1`, step size `1/8`, start `x0 = w0 = 1`: the first
   step gives `x1 = 3/4`, `w1 = 1`; the next step with the plus component gives
   `x2 = 19/32`; a refresh makes the next conditional variance `(x2 - w2)^2 = 25/1024`,
   no refresh makes it `169/1024`. The result holds for every `b` and either first-step
   component.

Not covered: the contraction Theorem 1 for general strongly convex finite sums.
-/
namespace OMA.S_arxiv_2611_32751

/-- Derivative of the component `f_sigma` on the line: `(a + sigma*s) x + sigma*b`
(`sigma = 1` is `f_+`, `sigma = -1` is `f_-`). -/
def compGrad (a s b σ x : ℚ) : ℚ := (a + σ * s) * x + σ * b

/-- The loopless SVRG direction `v = F'(w) + f_i'(x) - f_i'(w)`, where `F'(w) = a * w`
is the gradient of the average at the snapshot `w`. -/
def direction (a s b σ x w : ℚ) : ℚ := a * w + compGrad a s b σ x - compGrad a s b σ w

/-- One step from `(x, w)` with component `sigma`, step size `eta` and coin `C`:
`x' = x - eta v`, and the snapshot becomes the point before the step if `C`
(a refresh), otherwise it is kept. -/
def step (a s b η σ : ℚ) (C : Bool) (st : ℚ × ℚ) : ℚ × ℚ :=
  (st.1 - η * direction a s b σ st.1 st.2, if C then st.1 else st.2)

theorem main :
    (∀ (p : ℝ) (S h : ℕ → ℝ), (∀ t, S (t + 1) = (1 - p) * S t + p * h t) →
      ∀ t, S t = (1 - p) ^ t * S 0 +
          p * ∑ j ∈ Finset.range t, (1 - p) ^ (t - 1 - j) * h j) ∧
    (∀ (p : ℝ) (t : ℕ), (1 - p) ^ t +
          p * ∑ j ∈ Finset.range t, (1 - p) ^ (t - 1 - j) = 1) ∧
    (∀ a s b x w : ℚ,
      (1 / 2 : ℚ) * ((direction a s b 1 x w - a * x) ^ 2 +
          (direction a s b (-1) x w - a * x) ^ 2) = s ^ 2 * (x - w) ^ 2) ∧
    (∀ (b σ : ℚ), (σ = 1 ∨ σ = -1) →
      step 2 1 b (1 / 8) σ true (1, 1) = (3 / 4, 1) ∧
      step 2 1 b (1 / 8) 1 true (3 / 4, 1) = (19 / 32, 3 / 4) ∧
      step 2 1 b (1 / 8) 1 false (3 / 4, 1) = (19 / 32, 1) ∧
      (19 / 32 - 3 / 4 : ℚ) ^ 2 = 25 / 1024 ∧
      (19 / 32 - 1 : ℚ) ^ 2 = 169 / 1024) := by
  sorry

end OMA.S_arxiv_2611_32751
