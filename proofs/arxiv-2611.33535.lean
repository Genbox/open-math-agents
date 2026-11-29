import OMAStatements.S_arxiv_2611_33535

open OMA.S_arxiv_2611_33535

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33535.main := by
  intro n d hd
  constructor
  · intro i j hij hj
    have hdi := hd hij.le
    change i.val < j.val at hij
    unfold upperLength at hj ⊢
    omega
  · intro j k hjk hk
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hk
    obtain ⟨hkr, hdr⟩ := (Finset.mem_filter.mp hr).2
    let v : Fin n := ⟨k, hkr.trans r.isLt⟩
    have hkv : k < d v := hdr.trans_le (hd (show v ≤ r from hkr.le))
    have hvj : v ∈ lowerRows d j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hjk, hjk.trans hkv⟩
    have hvk : v ∉ lowerRows d k := fun h => (lt_irrefl k) (Finset.mem_filter.mp h).2.1
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨hi₁, hi₂⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjk.trans hi₁, hjk.trans hi₂⟩
    · intro h
      exact hvk (h ▸ hvj)