import OMAStatements.S_mo_115069
import Mathlib

theorem sunflower_aux {α : Type} [DecidableEq α] (m : ℕ) :
    ∀ (s : ℕ) (F : Finset (Finset α)), (∀ A ∈ F, A.card = s) →
    s.factorial * m ^ s < F.card →
    ∃ S ⊆ F, S.card = m + 1 ∧ ∃ Y : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y := by
  intro s
  induction s with
  | zero =>
    intro F hF hc
    exfalso
    have : F ⊆ {∅} := by
      intro A hA
      have := hF A hA
      simp [Finset.card_eq_zero.mp this]
    have := Finset.card_le_card this
    simp at hc this
    omega
  | succ s ih =>
    intro F hF hc
    classical
    let P := F.powerset.filter (fun D : Finset (Finset α) => (D : Set (Finset α)).PairwiseDisjoint id)
    have hPne : P.Nonempty := ⟨∅, by simp [P]⟩
    obtain ⟨D, hDP, hmax⟩ := Finset.exists_max_image P Finset.card hPne
    have hDF : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hDP).1
    have hDd : (D : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp hDP).2
    by_cases hbig : m + 1 ≤ D.card
    · obtain ⟨S, hSD, hSc⟩ := Finset.exists_subset_card_eq hbig
      refine ⟨S, hSD.trans hDF, hSc, ∅, ?_⟩
      intro A hA B hB hAB
      have := hDd (hSD hA) (hSD hB) hAB
      exact Finset.disjoint_iff_inter_eq_empty.mp this
    · push_neg at hbig
      let U := D.biUnion id
      have hU : U.card ≤ m * (s + 1) := by
        calc U.card ≤ D.card * (s + 1) := by
              apply Finset.card_biUnion_le_card_mul
              intro A hA
              simp [hF A (hDF hA)]
          _ ≤ m * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      have hmeet : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
        intro A hA
        by_contra hno
        push_neg at hno
        have hAD : A ∉ D := by
          intro hAD
          have hpos : A.Nonempty := by
            rw [← Finset.card_pos, hF A hA]; omega
          obtain ⟨x, hx⟩ := hpos
          exact hno x (Finset.mem_biUnion.mpr ⟨A, hAD, hx⟩) hx
        have hins : insert A D ∈ P := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hDF), ?_⟩
          rw [Finset.coe_insert]
          refine hDd.insert ?_
          intro B hB _
          have hd : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro x hxA hxB
            exact hno x (Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩) hxA
          exact hd
        have := hmax _ hins
        rw [Finset.card_insert_of_notMem hAD] at this
        omega
      have hex : ∃ x ∈ U, s.factorial * m ^ s < (F.filter (fun A => x ∈ A)).card := by
        by_contra hno
        push_neg at hno
        have h1 : F.card ≤ (U.biUnion (fun x => F.filter (fun A => x ∈ A))).card := by
          apply Finset.card_le_card
          intro A hA
          obtain ⟨x, hx, hxA⟩ := hmeet A hA
          exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have h2 : (U.biUnion (fun x => F.filter (fun A => x ∈ A))).card ≤ U.card * (s.factorial * m ^ s) :=
          Finset.card_biUnion_le_card_mul _ _ _ hno
        have h3 : U.card * (s.factorial * m ^ s) ≤ m * (s + 1) * (s.factorial * m ^ s) :=
          Nat.mul_le_mul_right _ hU
        have h4 : (s + 1).factorial * m ^ (s + 1) = m * (s + 1) * (s.factorial * m ^ s) := by
          rw [Nat.factorial_succ, pow_succ]; ring
        omega
      obtain ⟨x, -, hx⟩ := hex
      let Fx := F.filter (fun A => x ∈ A)
      let G := Fx.image (fun A => A.erase x)
      have hinj : Set.InjOn (fun A : Finset α => A.erase x) (Fx : Set (Finset α)) := by
        intro A hA B hB h
        have hAx : x ∈ A := (Finset.mem_filter.mp hA).2
        have hBx : x ∈ B := (Finset.mem_filter.mp hB).2
        have := congrArg (insert x) h
        simpa [Finset.insert_erase hAx, Finset.insert_erase hBx] using this
      have hGc : G.card = Fx.card := Finset.card_image_of_injOn hinj
      have hGs : ∀ A ∈ G, A.card = s := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        have hBx := Finset.mem_filter.mp hB
        rw [Finset.card_erase_of_mem hBx.2, hF B hBx.1]; rfl
      obtain ⟨S', hS'G, hS'c, Y, hY⟩ := ih G hGs (by rw [hGc]; exact hx)
      refine ⟨S'.image (insert x), ?_, ?_, insert x Y, ?_⟩
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hS'G hB)
        have hCx := Finset.mem_filter.mp hC
        rw [Finset.insert_erase hCx.2]; exact hCx.1
      · rw [Finset.card_image_of_injOn, hS'c]
        intro A hA B hB h
        have hAn : x ∉ A := by
          obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp (hS'G hA); simp
        have hBn : x ∉ B := by
          obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp (hS'G hB); simp
        have := congrArg (fun T => T.erase x) h
        simpa [Finset.erase_insert hAn, Finset.erase_insert hBn] using this
      · intro A hA B hB hAB
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
        have hne : A' ≠ B' := fun h => hAB (by rw [h])
        have := hY A' hA' B' hB' hne
        rw [← Finset.insert_inter_distrib, this]

theorem OMA.solution : type_of% @OMA.S_mo_115069.main := by
  intro α _ s k F hs hF
  cases k with
  | zero => exact ⟨∅, by simp, by simp, ∅, by simp⟩
  | succ m =>
    simp only [Nat.add_sub_cancel] at hF
    exact sunflower_aux m s F hs hF
