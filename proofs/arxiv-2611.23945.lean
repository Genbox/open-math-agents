import OMAStatements.S_arxiv_2611_23945
open OMA.S_arxiv_2611_23945

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23945.main := by
  intro R _ p q k l11 l12 l21 r11 r12 r21
  dsimp [bilinear, phi]
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
  ring_nf
  simp