import OMAStatements.S_arxiv_2610_15222
import Mathlib

open OMA.S_arxiv_2610_15222

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15222.main := by
  intro S pa pb wa wb hS ha hb
  have hpa : 0 < S + pa := by positivity
  have hpb : 0 < S + pb := by positivity
  have htotal : 0 < S + pa + pb := by positivity
  have hfactor : 0 < pa * pb / (S + pa + pb) := by positivity
  have hid : contribution S pa wa pb wb - contribution S pb wb pa wa =
      (pa * pb / (S + pa + pb)) * (priority S pa wa - priority S pb wb) := by
    unfold contribution priority
    field_simp
    ring
  constructor <;> intro h
  · have hprod : 0 ≤ (pa * pb / (S + pa + pb)) * (priority S pa wa - priority S pb wb) := by
      rw [← hid]
      linarith
    have : 0 ≤ priority S pa wa - priority S pb wb := (mul_nonneg_iff_of_pos_left hfactor).mp hprod
    linarith
  · have hdiff : 0 ≤ priority S pa wa - priority S pb wb := by linarith
    have hprod := mul_nonneg (le_of_lt hfactor) hdiff
    rw [← hid] at hprod
    linarith