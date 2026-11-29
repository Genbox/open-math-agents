import OMAStatements.S_arxiv_2611_24019
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_24019

private theorem cut_compl {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    cutSize G Sᶜ = cutSize G S := by
  unfold cutSize
  rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun h' => h h'.symm
      simp [h, h']

private theorem cut_lower {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (r : ℕ) (hreg : ∀ u, G.degree u = r)
    (hpos : 0 < S.card) (hs : S.card ≤ r) : r ≤ cutSize G S := by
  have hrow (u : V) (hu : u ∈ S) :
      r - S.card + 1 ≤ ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0 := by
    have hcap : (G.neighborFinset u ∩ S).card ≤ S.card - 1 := by
      rw [← Finset.card_erase_of_mem hu]
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hadj, hvS⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (((G.mem_neighborFinset u v).mp hadj))).symm, hvS⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := G.neighborFinset u) (fun v => v ∈ S)
    have heq : (G.neighborFinset u).filter (fun v => v ∈ S) = G.neighborFinset u ∩ S := by
      ext v
      simp
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hreg] at hsplit
    have hout : (Sᶜ.filter (fun v => G.Adj u v)) =
        (G.neighborFinset u).filter (fun v => v ∉ S) := by
      ext v
      simp [and_comm]
    rw [Finset.sum_boole, hout]
    change r - S.card + 1 ≤ ((G.neighborFinset u).filter (fun v => v ∉ S)).card
    omega
  have hmass : S.card * (r - S.card + 1) ≤ cutSize G S := by
    unfold cutSize
    calc
      S.card * (r - S.card + 1) = ∑ _ ∈ S, (r - S.card + 1) := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0 := Finset.sum_le_sum hrow
  calc
    r = S.card + (r - S.card) := by omega
    _ ≤ S.card + S.card * (r - S.card) :=
      Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (r - S.card) hpos) _
    _ = S.card * (r - S.card + 1) := by rw [Nat.mul_add, Nat.mul_one, add_comm]
    _ ≤ cutSize G S := hmass

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_24019.main := by
  intro V _ _ G _ n r hV hn hreg S hOdd
  by_cases hs : S.card ≤ n
  · apply cut_lower G S r hreg _ (hs.trans hn)
    obtain ⟨k, hk⟩ := hOdd
    omega
  · have hc := Finset.card_compl S
    rw [hV] at hc
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hsum : S.card + Sᶜ.card = 2 * n := by omega
    have hh : 0 < Sᶜ.card := by
      obtain ⟨k, hk⟩ := hOdd
      omega
    rw [← cut_compl G S]
    exact cut_lower G Sᶜ r hreg hh (by omega)