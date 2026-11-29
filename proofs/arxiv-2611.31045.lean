import OMAStatements.S_arxiv_2611_31045
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_31045

private noncomputable def pairing {ι : Type} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (u v : ι → ℝ) : ℝ :=
  ∑ i, u i * potential x v i

private theorem pairing_comm {ι : Type} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (u v : ι → ℝ) :
    pairing x u v = pairing x v u := by
  simp only [pairing, potential, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [dist_comm (x i) (x j)]
  ring

private theorem pairing_add_left {ι : Type} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (u v w : ι → ℝ) :
    pairing x (fun i => u i + v i) w = pairing x u w + pairing x v w := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

private theorem pairing_add_right {ι : Type} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (u v w : ι → ℝ) :
    pairing x w (fun i => u i + v i) = pairing x w u + pairing x w v := by
  rw [pairing_comm x w, pairing_add_left, pairing_comm x u w, pairing_comm x v w]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31045.main := by
  intro ι _ d x u v
  let δ : ι → ℝ := fun i => u i - v i
  have hu : u = fun i => v i + δ i := by
    funext i
    dsimp [δ]
    ring
  change pairing x u u = pairing x v v + 2 * pairing x δ v + pairing x δ δ
  rw [hu, pairing_add_left, pairing_add_right, pairing_add_right, pairing_comm x v δ]
  ring