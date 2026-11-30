import OMAStatements.S_arxiv_2606_30333

open scoped BigOperators
open OMA.S_arxiv_2606_30333

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_30333.main := by
  classical
  intro n J s hsym hdiag hs
  let B (a b : Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * J x y * b y
  have Bsub₁ (a b c : Fin n → ℝ) : B (a - b) c = B a c - B b c := by
    simp [B, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have Bsub₂ (a b c : Fin n → ℝ) : B a (b - c) = B a b - B a c := by
    simp [B, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have Bsym (a b : Fin n → ℝ) : B a b = B b a := by
    dsimp [B]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hsym x y]
    ring
  have hd (i : Fin n) : energy J (OMA.S_arxiv_2606_30333.flip s i) - energy J s =
      2 * s i * ∑ j, J i j * s j := by
    let d : Fin n → ℝ := fun j => if j = i then 2 * s i else 0
    have hf : OMA.S_arxiv_2606_30333.flip s i = s - d := by
      funext j
      by_cases h : j = i
      · subst j
        simp [OMA.S_arxiv_2606_30333.flip, d]
        ring
      · simp [OMA.S_arxiv_2606_30333.flip, d, h]
    have hds : B d s = 2 * s i * ∑ j, J i j * s j := by
      simp [B, d, Finset.mul_sum, mul_assoc]
    have hdd : B d d = 0 := by
      simp [B, d, hdiag]
    change -(1 / 2 : ℝ) * B (OMA.S_arxiv_2606_30333.flip s i) (OMA.S_arxiv_2606_30333.flip s i) -
      (-(1 / 2 : ℝ) * B s s) = _
    rw [hf, Bsub₁, Bsub₂, Bsub₂, Bsym s d, hdd, hds]
    ring
  constructor <;> intro h i <;> have hi := h i <;> have := hd i <;> linarith