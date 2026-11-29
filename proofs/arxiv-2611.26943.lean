import OMAStatements.S_arxiv_2611_26943
import Mathlib

open scoped PowerSeries.WithPiTopology
open OMA.S_arxiv_2611_26943

private theorem powerDifference {R : Type} [CommRing R] (x : R) (r : ℕ) :
    ∃ c : R, (1 - x) ^ (3 ^ (r + 1)) - (1 - x ^ 3) ^ (3 ^ r) =
      (3 : R) ^ (r + 1) * c := by
  induction r with
  | zero =>
    refine ⟨x ^ 2 - x, ?_⟩
    norm_num
    ring
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    let v : R := (1 - x ^ 3) ^ (3 ^ r)
    let t : R := (3 : R) ^ r
    have hu : (1 - x) ^ (3 ^ (r + 1)) = v + 3 * t * c := by
      have h : (1 - x) ^ (3 ^ (r + 1)) - v = (t * 3) * c := by
        simpa only [v, t, pow_succ (3 : R) r] using hc
      linear_combination h
    refine ⟨v ^ 2 * c + v * (3 * t) * c ^ 2 + 3 * t ^ 2 * c ^ 3, ?_⟩
    have hleft : (1 - x) ^ (3 ^ ((r + 1) + 1)) =
        ((1 - x) ^ (3 ^ (r + 1))) ^ 3 := by rw [pow_succ (3 : ℕ) (r + 1), pow_mul]
    have hright : (1 - x ^ 3) ^ (3 ^ (r + 1)) = v ^ 3 := by
      rw [pow_succ (3 : ℕ) r, pow_mul]
    rw [hleft, hright, hu]
    rw [pow_succ (3 : R) (r + 1), pow_succ (3 : R) r]
    change (v + 3 * t * c) ^ 3 - v ^ 3 = (t * 3 * 3) * _
    ring

private theorem multipliableEuler (R : Type) [CommRing R] [TopologicalSpace R]
    (k : ℕ) (hk : 0 < k) : Multipliable (eulerFactor R k) := by
  nontriviality R
  change Multipliable (fun i : ℕ => (1 : PowerSeries R) - PowerSeries.X ^ (k * (i + 1)))
  simp_rw [sub_eq_add_neg]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr
    (fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩)
  intro m hm
  rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
  norm_cast
  exact (Nat.lt_add_one_iff.mpr hm).trans_le (Nat.le_mul_of_pos_left _ hk)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26943.main := by
  intro k r hk
  let R := ZMod (3 ^ (r + 1))
  have hpow : (3 : R) ^ (r + 1) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, R] using ZMod.natCast_self (3 ^ (r + 1))
  have hthree : (3 : PowerSeries R) ^ (r + 1) = 0 := by
    simpa only [map_pow, map_ofNat, map_zero] using congrArg (PowerSeries.C (R := R)) hpow
  have hf (i : ℕ) : eulerFactor R k i ^ (3 ^ (r + 1)) =
      eulerFactor R (3 * k) i ^ (3 ^ r) := by
    obtain ⟨c, hc⟩ := powerDifference (PowerSeries.X (R := R) ^ (k * (i + 1))) r
    have he : k * (i + 1) * 3 = 3 * k * (i + 1) := by ring
    simpa only [eulerFactor, ← pow_mul, he, hthree, zero_mul, sub_eq_zero] using hc
  let φ := Int.castRingHom R
  have hm : Continuous (PowerSeries.map φ) := by
    rw [continuous_iff_continuousAt]
    intro f
    apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mpr
    intro d
    simp only [PowerSeries.coeff_map]
    exact (continuous_of_discreteTopology (f := φ)).continuousAt.tendsto.comp
      (PowerSeries.WithPiTopology.continuous_coeff ℤ d).continuousAt.tendsto
  have hmap (j : ℕ) (hj : 0 < j) :
      PowerSeries.map φ (etaProduct ℤ j) = etaProduct R j := by
    unfold etaProduct
    rw [(multipliableEuler ℤ j hj).map_tprod (PowerSeries.map φ) hm]
    simp only [eulerFactor, map_sub, map_one, map_pow, PowerSeries.map_X]
  change PowerSeries.map φ (etaProduct ℤ k ^ (3 ^ (r + 1))) =
    PowerSeries.map φ (etaProduct ℤ (3 * k) ^ (3 ^ r))
  rw [map_pow, map_pow, hmap k hk, hmap (3 * k) (by omega)]
  change (∏' i, eulerFactor R k i) ^ (3 ^ (r + 1)) =
    (∏' i, eulerFactor R (3 * k) i) ^ (3 ^ r)
  rw [← (multipliableEuler R k hk).tprod_pow, ← (multipliableEuler R (3 * k) (by omega)).tprod_pow]
  exact congrArg (fun f : ℕ → PowerSeries R => ∏' i, f i) (funext hf)