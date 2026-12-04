import OMAStatements.S_mo_385441
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_385441.main := by
  intro d Ω x y c r hc hr hball
  have hscale : volume (Metric.ball y (c*r)) =
      (ENNReal.ofReal c)^(d+1) * volume (Metric.ball x r) := by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball, ENNReal.ofReal_mul hc.le]
    simp only [Fintype.card_fin, mul_pow]
    ring
  rw [← hscale]
  exact measure_mono hball