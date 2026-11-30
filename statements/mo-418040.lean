import Mathlib

/-!
Source: https://mathoverflow.net/questions/418040
Formalization: AI-generated with Codex, submitted by @Genbox.

On the two-point space at distance one, let p and q be the masses assigned
to the first point. For radius r>0, ball masses agree everywhere exactly
when r>1 or p=q. Thus distinct probability measures are distance one in
the proposed metric. This finite-space example shows that the mixed-strategy
space can be an infinite discrete space; it does not decide equilibrium
existence.
-/
namespace OMA.S_mo_418040

noncomputable def mass (p r : ℝ) (b : Bool) : ℝ :=
  if 1 < r then 1 else if b then p else 1-p

theorem main : ∀ (p q : ℝ) (hpq : p ≠ q),
    sInf {r : ℝ | 0 < r ∧ ∀ b, mass p r b = mass q r b} = 1 := by
  sorry

end OMA.S_mo_418040
