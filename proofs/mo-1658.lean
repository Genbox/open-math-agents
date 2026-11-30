import OMAStatements.S_mo_1658
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_1658.main) := by
  intro h
  have hz : OMA.S_mo_1658.IsSignomial (fun _ => (0 : ℝ)) :=
    ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun x _ => by simpa using hasSum_zero⟩
  obtain ⟨k, _, hk⟩ := h _ _ hz hz
  have := (hk 1 one_pos).1
  exact lt_irrefl _ this
