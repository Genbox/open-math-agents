import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_372055

/-- https://mathoverflow.net/questions/372055
An alternating sequence with two distinct values has two convergent
subsequences but no limit in any Hausdorff topology. Applied to distinct
smooth L² solutions of the zero equation, this illustrates why subsequential
convergence alone cannot yield convergence of the whole sequence.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {α : Type*} [TopologicalSpace α] [T2Space α] (u v : α), u ≠ v →
    let f : ℕ → α := fun n => if n % 2 = 0 then u else v
    Filter.Tendsto (fun n => f (2 * n)) Filter.atTop (𝓝 u) ∧
    Filter.Tendsto (fun n => f (2 * n + 1)) Filter.atTop (𝓝 v) ∧
    ¬ ∃ l, Filter.Tendsto f Filter.atTop (𝓝 l) := by
  sorry

end OMA.S_mo_372055