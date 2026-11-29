import OMAStatements.S_arxiv_2611_06301
import Mathlib

open PowerSeries OMA.S_arxiv_2611_06301

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06301.main := by
  intro n k hn hk
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  let G : ℚ⟦X⟧ := PowerSeries.mk fun i => (i.choose j : ℚ)
  let H : ℚ⟦X⟧ := PowerSeries.mk fun i => ((j+i).choose j : ℚ)
  have hshift : G = H*X^j := by
    ext i
    rw [coeff_mul_X_pow']
    simp only [G,H,coeff_mk]
    split_ifs with h
    · rw [show j+(i-j)=i by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega : i < j), Nat.cast_zero]
  have hbase : G*(1-X)^(j+1) = X^j := by
    rw [hshift]
    calc
      _ = (H*(1-X)^(j+1))*X^j := by ring
      _ = _ := by
        change ((PowerSeries.mk fun i => ((j+i).choose j : ℚ))*(1-X)^(j+1))*X^j = X^j
        rw [mk_add_choose_mul_one_sub_pow_eq_one, one_mul]
  have hExpand : binomialExpansion n (j+1) = G.expand n hn.ne' := by
    ext i
    simp only [binomialExpansion, coeff_expand, G, coeff_mk, Nat.add_sub_cancel]
  rw [hExpand]
  have he := congrArg (PowerSeries.expand n hn.ne') hbase
  simpa only [map_mul,map_pow,map_sub,map_one,expand_X,pow_mul,Nat.add_sub_cancel] using he