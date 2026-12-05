import OMAStatements.S_mo_404630
import Mathlib
open CategoryTheory
open OMA.S_mo_404630

theorem OMA.solution : type_of% @OMA.S_mo_404630.main := by
  rintro ⟨m, hf, hs⟩
  obtain ⟨f, hf'⟩ := hs (fun i => 𝟙 (m i))
  obtain ⟨j, hj⟩ : ∃ j, f j = 0 := by
    classical
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (f.support)
    exact ⟨j, by simpa using hj⟩
  have h1 : (𝟙 (m j) : m j ⟶ m j) = 0 := by
    have := congrFun hf' j
    simp only [coproductComparison] at this
    rw [← this, hj]
  have hsub : ∀ g : m j ⟶ ModuleCat.of ℚ ℚ, g = 0 := by
    intro g
    have : g = 𝟙 (m j) ≫ g := by simp
    rw [this, h1]; simp
  let X : Families := fun _ => ModuleCat.of ℚ ℚ
  let φ : X ⟶ X := fun i => if i = j then 𝟙 _ else 0
  let ψ : X ⟶ X := fun i => 0
  have hne : φ ≠ ψ := by
    intro h
    have := congrFun h j
    simp only [φ, ψ, if_true] at this
    have h2 : (𝟙 (ModuleCat.of ℚ ℚ)) = 0 := this
    have := congrArg (fun t => (ModuleCat.Hom.hom t) (1:ℚ)) h2
    simp at this
  apply hne
  apply hf.map_injective
  have e : ∀ g : m ⟶ X, g ≫ φ = g ≫ ψ := by
    intro g
    funext i
    show g i ≫ φ i = g i ≫ ψ i
    by_cases hi : i = j
    · subst hi
      rw [hsub (g i)]; simp
    · simp [φ, ψ, hi]
  ext g
  simpa using e g
