import OMAStatements.S_mo_20419
import Mathlib

open OMA.S_mo_20419

namespace OMA.Proof_mo_20419

lemma jordan_apply (n : ℕ) (a : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    jordan n a v i = a * v i + (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0) := by
  unfold jordan
  by_cases h : i.val + 1 < n <;> simp [h]

lemma extend_apply_castSucc (n : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    extend n v i.castSucc = v i := by
  unfold extend; simp

lemma extend_apply_last (n : ℕ) (v : Fin n → ℂ) :
    extend n v (Fin.last n) = 0 := by
  unfold extend; simp

lemma jordan_inj (n : ℕ) (a : ℂ) (ha : a ≠ 0) : Function.Injective (jordan n a) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h : ∀ k : ℕ, ∀ i : Fin n, n - k ≤ i.val → v i = 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      have h1 := congrFun hv i
      rw [jordan_apply] at h1
      by_cases h2 : i.val + 1 < n
      · have := ih ⟨i.val + 1, h2⟩ (by simp; omega)
        simp [h2, this] at h1
        rcases h1 with h1 | h1
        · exact absurd h1 ha
        · exact h1
      · simp [h2] at h1
        rcases h1 with h1 | h1
        · exact absurd h1 ha
        · exact h1
  funext i
  exact h n i (by omega)

theorem main_proof : type_of% @OMA.S_mo_20419.main := by
  intro n a ha
  have hinj := jordan_inj (n + 1) a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · intro x y hxy
    funext i
    have := congrFun hxy i.castSucc
    rwa [extend_apply_castSucc, extend_apply_castSucc] at this
  · intro v
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [extend_apply_last, jordan_apply]
      simp [extend_apply_last]
    · rw [jordan_apply]
      simp only [extend_apply_castSucc]
      rw [jordan_apply]
      by_cases h : j.val + 1 < n
      · simp only [Fin.val_castSucc, h, dite_true]
        rw [dif_pos (by omega)]
        congr 1
        exact extend_apply_castSucc n v ⟨j.val + 1, h⟩
      · have hj : j.val + 1 = n := by omega
        simp only [Fin.val_castSucc, h, dite_false]
        rw [dif_pos (by omega)]
        congr 1
        have := extend_apply_last n v
        convert this using 2
        ext; simp [hj]
  · have hle : LinearMap.range (extend n) ≤ LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) (Fin.last n)) := by
      rintro _ ⟨v, rfl⟩
      simp [extend_apply_last]
    let g := (LinearMap.range (extend n)).liftQ (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) (Fin.last n)) hle
    have hg : Function.Bijective g := by
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ (by
          intro x hx
          refine ⟨fun i => x i.castSucc, ?_⟩
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [extend_apply_last]; simpa using hx.symm
          · rw [extend_apply_castSucc])]
      · intro c
        exact ⟨Submodule.Quotient.mk (Pi.single (Fin.last n) c), by simp [g]⟩
    refine ⟨LinearEquiv.ofBijective g hg, fun v => ?_⟩
    simp only [LinearEquiv.ofBijective_apply, g, Submodule.liftQ_apply]
    simp [jordan_apply]

end OMA.Proof_mo_20419

theorem OMA.solution : type_of% @OMA.S_mo_20419.main := OMA.Proof_mo_20419.main_proof
