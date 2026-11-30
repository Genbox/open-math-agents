import OMAStatements.S_mo_171805

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_171805.main := by
  intro p hp
  constructor
  · intro N
    have h := Finset.card_erase_add_one (Finset.mem_univ (0 : Fin N → ZMod p))
    simpa using h
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / p)
      (by rw [div_lt_one (by linarith : (0 : ℝ) < p)]; linarith : (1 : ℝ) / p < 1)
    simpa using h.const_sub 1