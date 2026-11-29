import OMAStatements.S_arxiv_2611_29669
import Mathlib

open OMA.S_arxiv_2611_29669

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29669.main := by
  intro m Q x h
  apply Finset.card_le_card
  intro d hd
  simp only [coprimeCount, Finset.mem_filter] at *
  exact ⟨hd.1, Nat.Coprime.of_dvd_right h hd.2⟩