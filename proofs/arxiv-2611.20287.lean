import OMAStatements.S_arxiv_2611_20287
import Mathlib

open OMA.S_arxiv_2611_20287

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_20287.main := by
  intro α inst w r hr f
  exact (Finset.card_filter_le _ _).trans Finset.card_image_le