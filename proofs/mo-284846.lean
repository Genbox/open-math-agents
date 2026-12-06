import OMAStatements.S_mo_284846
import Mathlib

namespace OMA.Proof_mo_284846

open OMA.S_mo_284846

theorem part2 (G : Type) [Group G] [Fintype G] (f : MonoidAlgebra ℝ G) (m : ℕ)
    (hm : Fintype.card G ≤ m) :
    rightAnnihilator (f ^ m) = rightAnnihilator (f ^ Fintype.card G) := by
  have hfr : Module.finrank ℝ (MonoidAlgebra ℝ G) = Fintype.card G := by
    rw [LinearEquiv.finrank_eq (MonoidAlgebra.coeffLinearEquiv ℝ)]; exact Module.finrank_finsupp_self ℝ
  have : FiniteDimensional ℝ (MonoidAlgebra ℝ G) := Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℝ).symm
  have key := Module.End.ker_pow_eq_ker_pow_finrank_of_le
    (f := LinearMap.mulLeft ℝ f) (m := m) (by rw [hfr]; exact hm)
  rw [hfr] at key
  ext g
  have h1 : ∀ k : ℕ, g ∈ rightAnnihilator (f ^ k) ↔ g ∈ LinearMap.ker ((LinearMap.mulLeft ℝ f) ^ k) := by
    intro k
    simp [rightAnnihilator, LinearMap.pow_mulLeft]
  rw [h1, h1, key]

theorem part1 (G : Type) [Group G] (f : MonoidAlgebra ℝ G)
    (hN : IsNoetherianRing (MonoidAlgebra ℝ G)ᵐᵒᵖ) :
    ∃ n : ℕ, ∀ m ≥ n, rightAnnihilator (f ^ m) = rightAnnihilator (f ^ n) := by
  let I : ℕ →o Ideal (MonoidAlgebra ℝ G)ᵐᵒᵖ :=
    ⟨fun m => { carrier := {y | f ^ m * MulOpposite.unop y = 0}
                add_mem' := by intro a b ha hb; simp_all [mul_add]
                zero_mem' := by simp
                smul_mem' := by
                  intro c y hy
                  simp only [Set.mem_setOf_eq, smul_eq_mul, MulOpposite.unop_mul] at hy ⊢
                  rw [← mul_assoc, hy, zero_mul] },
     by
      intro a b hab y hy
      have hy' : f ^ a * MulOpposite.unop y = 0 := hy
      show f ^ b * MulOpposite.unop y = 0
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [add_comm, pow_add, mul_assoc, hy', mul_zero]⟩
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr hN) I
  refine ⟨n, fun m hm => ?_⟩
  have := hn m hm
  ext g
  have h2 : ∀ k : ℕ, g ∈ rightAnnihilator (f ^ k) ↔ MulOpposite.op g ∈ I k := fun k => by
    exact Iff.rfl
  rw [h2, h2, this]

end OMA.Proof_mo_284846

theorem OMA.solution : type_of% @OMA.S_mo_284846.main :=
  fun G _ f => ⟨OMA.Proof_mo_284846.part1 G f, fun {_} m hm => OMA.Proof_mo_284846.part2 G f m hm⟩
