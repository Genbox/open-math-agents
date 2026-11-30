import OMAStatements.S_mo_171968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_171968.main := by
  intro k S _ z h X hX hcl
  classical
  let T : Finset S := X ∪ (X ×ˢ X).image (fun p => p.1 * p.2) ∪ {z}
  have hzz : z * z * z = z := h z z z
  have hz_l : ∀ b : S, z * b = z := fun b => by
    calc z * b = z * z * z * b := by rw [hzz]
      _ = z * z * (z * b) := by simp only [mul_assoc]
      _ = z := h _ _ _
  have hz_r : ∀ b : S, b * z = z := fun b => by
    calc b * z = b * (z * z * z) := by rw [hzz]
      _ = (b * z) * z * z := by simp only [mul_assoc]
      _ = z := h _ _ _
  have hclosed : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T := by
    intro a ha b hb
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_singleton] at ha hb ⊢
    have hzT : a * b = z → True := fun _ => trivial
    rcases ha with (ha | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩) | rfl
    · rcases hb with (hb | ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩) | rfl
      · exact Or.inl (Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩)
      · right; rw [← mul_assoc]; exact h _ _ _
      · right; exact hz_r a
    · rcases hb with (hb | ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩) | rfl
      · right; exact h _ _ _
      · right; rw [← mul_assoc]; exact h _ _ _
      · right; exact hz_r _
    · right; exact hz_l _
  have hall : ∀ s : S, s ∈ T := by
    intro s
    have hs : s ∈ Subsemigroup.closure (X : Set S) := by rw [hcl]; trivial
    refine Subsemigroup.closure_induction (p := fun s _ => s ∈ T) ?_ ?_ hs
    · intro x hx
      simp only [T, Finset.mem_union]
      exact Or.inl (Or.inl hx)
    · intro a b _ _ ha hb
      exact hclosed a ha b hb
  have hfin : Finite S := Finite.of_injective (fun s : S => (⟨s, hall s⟩ : T)) (fun a b hab => by
    simpa using hab)
  refine ⟨hfin, ?_⟩
  have hc : Nat.card S ≤ T.card := by
    calc Nat.card S ≤ Nat.card T := Nat.card_le_card_of_injective (fun s : S => (⟨s, hall s⟩ : T))
          (fun a b hab => by simpa using hab)
      _ = T.card := by simp
  have hT : T.card ≤ k ^ 2 + k + 1 := by
    calc T.card ≤ (X ∪ (X ×ˢ X).image (fun p => p.1 * p.2)).card + ({z} : Finset S).card :=
          Finset.card_union_le _ _
      _ ≤ (X.card + ((X ×ˢ X).image (fun p => p.1 * p.2)).card) + 1 := by
          gcongr
          · exact Finset.card_union_le _ _
          · simp
      _ ≤ X.card + (X ×ˢ X).card + 1 := by
          gcongr
          exact Finset.card_image_le
      _ ≤ k + k * k + 1 := by
          rw [Finset.card_product]
          gcongr
      _ = k ^ 2 + k + 1 := by ring
  omega
