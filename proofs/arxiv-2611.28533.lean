import OMAStatements.S_arxiv_2611_28533
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28533.main := by
  constructor
  · intro K _ p hp _ _ f hf
    have h := Polynomial.expand_contract p hf hp.out.ne_zero
    let F := Polynomial.contract p f
    change Polynomial.expand K p F = f at h
    refine ⟨⟨F, ?_⟩, ⟨F.map (frobeniusEquiv K p).symm, ?_⟩⟩
    · rw [← h, Polynomial.coe_expand, Polynomial.comp]
    · rw [← h, polynomial_expand_eq]
  · intro p hp f hf
    have h := Polynomial.expand_contract p hf hp.out.ne_zero
    let F := Polynomial.contract p f
    change Polynomial.expand (ZMod p) p F = f at h
    have hF : Polynomial.expand (ZMod p) p F = F.comp (X ^ p) := by
      rw [Polynomial.coe_expand, Polynomial.comp]
    have hfr : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext a
      exact ZMod.pow_card a
    refine ⟨F, h.symm.trans hF, ?_⟩
    rw [← hF, ← Polynomial.map_frobenius_expand, hfr, Polynomial.map_id]