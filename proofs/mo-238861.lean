import OMAStatements.S_mo_238861

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  constructor
  · intro x y
    have hn : f y*g x-f x*g y = -(f x*g y-f y*g x) := by ring
    have hd : y-x = -(x-y) := by ring
    rw [hn, hd, neg_div_neg_eq]
  · have hh : HasDerivAt (fun x => f x*g a-f a*g x) (deriv f a*g a-f a*deriv g a) a :=
      (hf.hasDerivAt.mul_const (g a)).sub (hg.hasDerivAt.const_mul (f a))
    have ht := hh.tendsto_slope
    change Tendsto (fun x => slope (fun t => f t*g a-f a*g t) a x) (𝓝[≠] a) _ at ht
    simpa [slope_def_field, div_eq_mul_inv, mul_comm] using ht