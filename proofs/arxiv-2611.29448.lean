import OMAStatements.S_arxiv_2611_29448
import Mathlib

open OMA.S_arxiv_2611_29448

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29448.main := by
  classical
  intro n q G f hq hf
  obtain ⟨hinj, hweights⟩ := hf
  constructor
  · intro a b hab
    apply hinj
    apply Fin.ext
    have ha := (f a).isLt
    have hb := (f b).isLt
    have hc := congrArg Fin.val hab
    simp only [complement] at hc
    omega
  · have heq : edgeWeights G (complement f) = edgeWeights G f := by
      unfold edgeWeights
      congr 1
      funext e
      simp only [complement]
      have ha := (f e.1).isLt
      have hb := (f e.2).isLt
      simp only [Nat.dist]
      omega
    rw [heq, hweights]