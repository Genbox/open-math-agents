import Mathlib

/-!
# Undershoot at and inside the end of a finite sumset

Source: https://arxiv.org/abs/2611.33046, Lemma 2.3(i) and (iii),
by Prashant Chaudhary and Kapil Khandelwal.

The maximum of the h-fold sumset is h times the largest summand.
Above that endpoint, the undershoot is the distance to the endpoint.
Removing any interior member strictly increases the total undershoot.
-/

namespace OMA.S_arxiv_2611_33046

/-- The set of sums of exactly h, possibly repeated, elements of A. -/
noncomputable def sumset (A : Finset ℕ) (h : ℕ) : Finset ℕ := by
  classical
  exact Finset.univ.image (fun f : Fin h → A => ∑ i, (f i).val)

/-- Supremum of the sumset members at or below the target. -/
def predecessor (S : Finset ℕ) (target : ℕ) : ℕ :=
  (S.filter (· ≤ target)).sup id

def undershoot (S : Finset ℕ) (target : ℕ) : ℕ :=
  target - predecessor S target

def total (S : Finset ℕ) (endpoint : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (endpoint + 1), undershoot S t

theorem main :
    ∀ (A : Finset ℕ) (d h : ℕ), 0 ∈ A → d ∈ A → (∀ a ∈ A, a ≤ d) →
      (∀ t, h * d ≤ t → undershoot (sumset A h) t = t - h * d) ∧
      (∀ x ∈ sumset A h, 0 < x → x < h * d →
        total (sumset A h) (h * d) < total ((sumset A h).erase x) (h * d)) := by
  sorry

end OMA.S_arxiv_2611_33046