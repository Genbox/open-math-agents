import OMAStatements.S_arxiv_2611_27275
import Mathlib

open OMA.S_arxiv_2611_27275

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27275.main := by
  intro G V I _ _ _ _ _ _ cls lines heq htrans
  have action (g : G) (L : Finset V) :
      rowType cls (imageLine g L) = rowType cls L ∧
      maxCount cls (imageLine g L) = maxCount cls L ∧
      maximal cls (imageLine g L) = (maximal cls L).map (MulAction.toPerm g).toEmbedding := by
    let e : I ≃ I := MulAction.toPerm g
    have hcount (i : I) : classCount cls (imageLine g L) (e i) = classCount cls L i := by
      unfold classCount imageLine
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      change (v ∈ L ∧ cls (g • v) = g • i) ↔ (v ∈ L ∧ cls v = i)
      rw [heq]
      exact and_congr_right (fun _ => e.injective.eq_iff)
    have hrow : rowType cls (imageLine g L) = rowType cls L := by
      unfold rowType
      conv_lhs =>
        rw [← Finset.map_univ_equiv e]
        change ((Finset.univ : Finset I).val.map e).map _
        rw [Multiset.map_map]
      congr 1
      funext i
      exact hcount i
    have hmax : maxCount cls (imageLine g L) = maxCount cls L := by
      unfold maxCount
      apply le_antisymm <;> apply Finset.sup_le
      · intro j _
        obtain ⟨i, rfl⟩ := e.surjective j
        rw [hcount]
        exact Finset.le_sup (Finset.mem_univ i)
      · intro i _
        rw [← hcount i]
        exact Finset.le_sup (Finset.mem_univ (e i))
    have hclass : maximal cls (imageLine g L) = (maximal cls L).map e.toEmbedding := by
      ext j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      simp [maximal, hmax, hcount]
    exact ⟨hrow, hmax, hclass⟩
  constructor
  · intro L hL L' hL'
    obtain ⟨g, h⟩ := htrans L hL L' hL'
    subst L'
    obtain ⟨hrow, hmax, hclass⟩ := action g L
    exact ⟨hrow.symm, hmax.symm, by rw [hclass, Finset.card_map]⟩
  · exact fun g L => (action g L).2.2