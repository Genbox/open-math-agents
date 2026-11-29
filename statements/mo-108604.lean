import Mathlib

/-!
# Empty bins for two balls and two bins
The question asks for the distribution of the number of empty bins. With
two independent uniformly distributed balls and two equiprobable bins,
two of the four assignments have no empty bin and two have one empty bin.

Source: https://mathoverflow.net/questions/108604
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_108604

def emptyCount (f : Fin 2 → Fin 2) : ℕ :=
  (Finset.univ.filter fun bin : Fin 2 => ∀ ball : Fin 2, f ball ≠ bin).card

theorem main : ((Finset.univ : Finset (Fin 2 → Fin 2)).filter fun f => emptyCount f = 0).card = 2 ∧
    ((Finset.univ : Finset (Fin 2 → Fin 2)).filter fun f => emptyCount f = 1).card = 2 := by sorry

end OMA.S_mo_108604