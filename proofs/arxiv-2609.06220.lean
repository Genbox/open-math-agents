import OMAStatements.S_arxiv_2609_06220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06220.main := by
  intro P _ M h a ha b hb x hax hxb
  by_contra hx
  have hxa : x ≠ a := by intro he; exact hx (he ▸ ha)
  have hxb' : x ≠ b := by intro he; exact hx (he ▸ hb)
  have hab : a < x := lt_of_le_of_ne hax (Ne.symm hxa)
  have hxb'' : x < b := lt_of_le_of_ne hxb hxb'
  have hxa' : x < a := (h x hx a ha b hb).1.mpr hxb''
  exact (lt_asymm hab hxa')