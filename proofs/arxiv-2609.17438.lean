import OMAStatements.S_arxiv_2609_17438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17438.main := by
  intro G X _ act h1 hm
  let op := OMA.S_arxiv_2609_17438.op act
  change (∀ p, op p p = p) ∧ (∀ q, ∃ r : X × G → X × G, ∀ p, r (op p q) = p ∧ op (r p) q = p) ∧ _
  constructor
  · rintro ⟨x,g⟩
    simp [op, OMA.S_arxiv_2609_17438.op, h1]
  constructor
  · rintro ⟨y,h⟩
    refine ⟨fun p => (act p.1 (p.2*h⁻¹), h*p.2*h⁻¹), ?_⟩
    rintro ⟨x,g⟩
    simp [op, OMA.S_arxiv_2609_17438.op, hm, h1, mul_assoc]
  · rintro ⟨x,g⟩ ⟨y,h⟩ ⟨z,k⟩
    simp [op, OMA.S_arxiv_2609_17438.op, hm, h1, mul_assoc]