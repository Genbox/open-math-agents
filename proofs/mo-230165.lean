import OMAStatements.S_mo_230165
import Mathlib

open Set
open scoped Manifold ContDiff

namespace OMA.Proof_mo_230165

theorem main_proof : type_of% @OMA.S_mo_230165.main := by
  intro E H M A J L _ _ _ _ _ I _ leaves f U hopen hcover
  constructor
  · rintro ⟨F, hF, hFf⟩ j
    have : (fun x => f (leaves.symm x).1 (leaves.symm x).2) = F := by
      funext x
      have := hFf (leaves.symm x).1 (leaves.symm x).2
      simpa using this.symm
    rw [this]
    exact hF.contMDiffOn
  · intro h
    refine ⟨fun x => f (leaves.symm x).1 (leaves.symm x).2, ?_, fun a y => by show f (leaves.symm (leaves ⟨a, y⟩)).1 (leaves.symm (leaves ⟨a, y⟩)).2 = f a y; rw [Equiv.symm_apply_apply]⟩
    intro x
    obtain ⟨j, hj⟩ := hcover x
    exact (h j).contMDiffAt ((hopen j).mem_nhds hj)

end OMA.Proof_mo_230165

theorem OMA.solution : type_of% @OMA.S_mo_230165.main := OMA.Proof_mo_230165.main_proof
