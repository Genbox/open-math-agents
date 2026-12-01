import OMAStatements.S_mo_206908
import Mathlib

open OMA.S_mo_206908

theorem lin_pw : concurrentTriples.Pairwise (fun l1 l2 => (l1 ∩ l2).card ≤ 1) := by
  decide +kernel

theorem lin_aux : ∀ l1 ∈ concurrentTriples, ∀ l2 ∈ concurrentTriples,
    l1 ≠ l2 → (l1 ∩ l2).card ≤ 1 := by
  intro l1 h1 l2 h2 hne
  haveI : Std.Symm (fun l1 l2 : Finset (Fin 13) => (l1 ∩ l2).card ≤ 1) :=
    ⟨fun x y h => by rwa [Finset.inter_comm]⟩
  exact lin_pw.forall h1 h2 hne

theorem exch_aux (s t : Finset (Fin 13)) (hs3 : s.card = 3) (ht3 : t.card = 3)
    (hsL : s ∉ concurrentTriples) (htL : t ∉ concurrentTriples)
    (a : Fin 13) (has : a ∈ s) (hat : a ∉ t) :
    ∃ b ∈ t, b ∉ s ∧ insert b (s.erase a) ∉ concurrentTriples := by
  by_contra hcon
  push_neg at hcon
  have hp : (s.erase a).card = 2 := by rw [Finset.card_erase_of_mem has, hs3]
  have hne : ∃ b0 ∈ t, b0 ∉ s := by
    by_contra h
    push_neg at h
    have : t = s := Finset.eq_of_subset_of_card_le h (by omega)
    exact hat (this ▸ has)
  obtain ⟨b0, hb0t, hb0s⟩ := hne
  have hb0p : b0 ∉ s.erase a := fun h => hb0s (Finset.mem_of_mem_erase h)
  by_cases h2 : ∃ b1 ∈ t, b1 ∉ s ∧ b1 ≠ b0
  · obtain ⟨b1, hb1t, hb1s, hb1⟩ := h2
    have hb1p : b1 ∉ s.erase a := fun h => hb1s (Finset.mem_of_mem_erase h)
    have l1 := hcon b0 hb0t hb0s
    have l2 := hcon b1 hb1t hb1s
    have hne12 : insert b0 (s.erase a) ≠ insert b1 (s.erase a) := by
      intro h
      have : b0 ∈ insert b1 (s.erase a) := h ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 this with h' | h'
      · exact hb1 h'.symm
      · exact hb0p h'
    have hc := lin_aux _ l1 _ l2 hne12
    have hsub : s.erase a ⊆ insert b0 (s.erase a) ∩ insert b1 (s.erase a) :=
      Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    have := Finset.card_le_card hsub
    omega
  · push_neg at h2
    have hsub : t ⊆ insert b0 (s.erase a) := by
      intro x hx
      by_cases hxs : x ∈ s
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun h => hat (h ▸ hx), hxs⟩)
      · rw [h2 x hx hxs]; exact Finset.mem_insert_self _ _
    have hcard : (insert b0 (s.erase a)).card = 3 := by
      rw [Finset.card_insert_of_notMem hb0p, hp]
    have : t = insert b0 (s.erase a) := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact htL (this ▸ hcon b0 hb0t hb0s)

theorem OMA.solution : type_of% @OMA.S_mo_206908.main := by
  have hex : IsRybnikovBase (↑({0, 1, 3} : Finset (Fin 13)) : Set (Fin 13)) :=
    ⟨{0, 1, 3}, rfl, by decide, by decide⟩
  have exch : Matroid.ExchangeProperty IsRybnikovBase := by
    rintro X Y ⟨s, rfl, hs3, hsL⟩ ⟨t, rfl, ht3, htL⟩ a ⟨has, hat⟩
    have has' : a ∈ s := by simpa using has
    have hat' : a ∉ t := by simpa using hat
    obtain ⟨b, hbt, hbs, hbL⟩ := exch_aux s t hs3 ht3 hsL htL a has' hat'
    refine ⟨b, ⟨by simpa using hbt, by simpa using hbs⟩, insert b (s.erase a), ?_, ?_, hbL⟩
    · ext x; simp [Finset.coe_erase]
    · rw [Finset.card_insert_of_notMem (by simp [hbs]), Finset.card_erase_of_mem has', hs3]
  refine ⟨Matroid.ofIsBaseOfFinite Set.finite_univ IsRybnikovBase ⟨_, hex⟩ exch
    (fun _ _ => Set.subset_univ _), rfl, ?_, fun B => Iff.rfl⟩
  have hB : (Matroid.ofIsBaseOfFinite Set.finite_univ IsRybnikovBase ⟨_, hex⟩ exch
    (fun _ _ => Set.subset_univ _)).IsBase (↑({0, 1, 3} : Finset (Fin 13)) : Set (Fin 13)) := hex
  rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]
  decide
