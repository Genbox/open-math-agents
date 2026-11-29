import Mathlib

/-!
# Duality preserves minimal and maximal Boolean signed preclones

Source: https://arxiv.org/abs/2611.33066, Lemma 7.5.
Authors: Peter Jipsen, Erkko Lehtonen, and Reinhard Pöschel.

Conjugating a Boolean operation by Boolean negation leaves its signs
unchanged. Sign-preserving reindexing combines the permutation,
fictitious-argument, and equal-sign identification operations.
-/

namespace OMA.S_arxiv_2611_33066

structure SignedOperation where
  slots : ℕ
  sign : Fin (slots + 1) → Bool
  eval : (Fin (slots + 1) → Bool) → Bool

def identity : SignedOperation :=
  ⟨0, fun _ => false, fun x => x 0⟩

def reindex (f : SignedOperation) (m : ℕ) (e : Fin (f.slots + 1) → Fin (m + 1))
    (s : Fin (m + 1) → Bool) : SignedOperation :=
  ⟨m, s, fun x => f.eval (fun i => x (e i))⟩

def composeFirst (f g : SignedOperation) : SignedOperation where
  slots := g.slots + f.slots
  sign i := Fin.addCases (fun j => Bool.xor (f.sign 0) (g.sign j))
    (fun j => f.sign j.succ) (Fin.cast (by omega) i)
  eval x := f.eval (Fin.cons
    (g.eval (fun j => x (Fin.cast (by omega) (Fin.castAdd f.slots j))))
    (fun j => x (Fin.cast (by omega) (Fin.natAdd (g.slots + 1) j))))

def dual (f : SignedOperation) : SignedOperation :=
  ⟨f.slots, f.sign, fun x => !(f.eval (fun i => !(x i)))⟩

structure IsPreclone (S : Set SignedOperation) : Prop where
  mem_identity : identity ∈ S
  mem_reindex : ∀ f ∈ S, ∀ m e s, (∀ i, s (e i) = f.sign i) → reindex f m e s ∈ S
  mem_composeFirst : ∀ f ∈ S, ∀ g ∈ S, composeFirst f g ∈ S

def generated (S : Set SignedOperation) : Set SignedOperation :=
  {f | ∀ T, IsPreclone T → S ⊆ T → f ∈ T}

def IsMinimal (S : Set SignedOperation) : Prop :=
  generated ∅ ⊂ S ∧
    ∀ T, IsPreclone T → T ⊆ S → generated ∅ ⊂ T → S ⊆ T

def IsMaximal (S : Set SignedOperation) : Prop :=
  S ⊂ Set.univ ∧
    ∀ T, IsPreclone T → S ⊆ T → T ⊂ Set.univ → T ⊆ S

theorem main : ∀ f : SignedOperation,
    (IsMinimal (generated {f}) ↔ IsMinimal (generated {dual f})) ∧
    (IsMaximal (generated {f}) ↔ IsMaximal (generated {dual f})) := by
  sorry

end OMA.S_arxiv_2611_33066