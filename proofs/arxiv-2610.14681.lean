import OMAStatements.S_arxiv_2610_14681
import Mathlib

open OMA.S_arxiv_2610_14681

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14681.main := by
  intro V G a b p x u v w hp hxv hxu hxw horder
  have hu := (hp x u (G.ne_of_adj hxu)).mp hxu
  have hw := (hp x w (G.ne_of_adj hxw)).mp hxw
  apply (hp x v hxv).mpr
  rcases horder with ⟨hxu', huv, hvw⟩ | ⟨huv, hvw, hwx⟩
  · rw [abs_of_nonpos (by omega : p x - p u ≤ 0)] at hu
    rw [abs_of_nonpos (by omega : p x - p w ≤ 0)] at hw
    rw [abs_of_nonpos (by omega : p x - p v ≤ 0)]
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ p x - p u)] at hu
    rw [abs_of_nonneg (by omega : 0 ≤ p x - p w)] at hw
    rw [abs_of_nonneg (by omega : 0 ≤ p x - p v)]
    omega