import OMAStatements.S_arxiv_2607_11161
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_11161.main := by
  intro G inst A B
  have hprod : ∀ a b : G, a ∈ A → a ∉ B → b ∈ B → b ∉ A →
      a*b ∉ A ∧ a*b ∉ B ∧ a*b ≠ 1 := by
    intro a b ha haB hb hbA
    have hA : a*b ∉ A := by
      intro hab
      apply hbA
      have := A.mul_mem (A.inv_mem ha) hab
      simpa [mul_assoc] using this
    have hB : a*b ∉ B := by
      intro hab
      apply haB
      have := B.mul_mem hab (B.inv_mem hb)
      simpa [mul_assoc] using this
    exact ⟨hA, hB, fun he => hA (he ▸ A.one_mem)⟩
  refine ⟨hprod, ?_⟩
  intro hcover
  classical
  by_contra h
  push_neg at h
  have ha : ∃ a : G, a ∉ A := by
    by_contra hn
    apply h.1
    apply top_unique
    intro g hg
    by_contra hg'
    exact hn ⟨g, hg'⟩
  have hb : ∃ b : G, b ∉ B := by
    by_contra hn
    apply h.2
    apply top_unique
    intro g hg
    by_contra hg'
    exact hn ⟨g, hg'⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have haB : a ∈ B := (hcover a).resolve_left ha
  have hbA : b ∈ A := (hcover b).resolve_right hb
  have hc := hprod b a hbA hb haB ha
  exact (hcover (b*a)).elim hc.1 hc.2.1