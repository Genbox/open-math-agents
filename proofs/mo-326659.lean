import OMAStatements.S_mo_326659
import Mathlib

namespace OMA.Helper_mo_326659

def viol (a : ℕ) : Prop :=
  ∃ S ∈ (Finset.univ : Finset (Fin 12)).powerset,
    (S.biUnion fun i => Finset.univ.filter fun d : Fin 12 => ((d : ℕ) + 1) ∣ a + (i : ℕ)).card < S.card

instance (a : ℕ) : Decidable (viol a) := by unfold viol; infer_instance

lemma allviol : ∀ a ∈ Finset.Ioo 12 110, viol a := by decide +kernel

lemma hall (a : ℕ) (h : viol a) :
    ¬ ∃ σ : Fin 12 → Fin 12, Function.Bijective σ ∧ ∀ i : Fin 12, ((σ i : ℕ) + 1) ∣ a + (i : ℕ) := by
  rintro ⟨σ, hb, hd⟩
  obtain ⟨S, -, hS⟩ := h
  have := Finset.card_le_card_of_injOn σ (s := S)
    (t := S.biUnion fun i => Finset.univ.filter fun d : Fin 12 => ((d : ℕ) + 1) ∣ a + (i : ℕ))
    (fun i hi => by
      simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.coe_filter,
        Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨i, hi, hd i⟩) hb.injective.injOn
  omega

end OMA.Helper_mo_326659

open OMA.Helper_mo_326659 in
theorem OMA.solution : type_of% @OMA.S_mo_326659.main := by
  constructor
  · refine ⟨by norm_num, ![9,2,7,0,5,4,3,8,1,6,11,10], by decide, ?_⟩
    decide
  · rintro a ⟨ha, h⟩
    by_contra hlt
    push_neg at hlt
    exact hall a (allviol a (Finset.mem_Ioo.2 ⟨ha, hlt⟩)) h
