import OMAStatements.S_mo_122378
import Mathlib

def amH {X : Type} (f : X → ℝ × X × X) : X → List Bool → ℝ
  | x, [] => (f x).1
  | x, false :: xs => amH f (f x).2.1 xs
  | x, true :: xs => amH f (f x).2.2 xs

theorem OMA.solution : type_of% @OMA.S_mo_122378.main := by
  intro X f
  refine ⟨amH f, ?_, ?_⟩
  · intro x
    simp only [OMA.S_mo_122378.adouble2Unfold]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> rfl
  · intro g hg
    funext x xs
    induction xs generalizing x with
    | nil => have := congrArg Prod.fst (hg x); simp [OMA.S_mo_122378.adouble2Unfold, amH] at this ⊢; exact this
    | cons b xs ih =>
      have h := hg x
      simp only [OMA.S_mo_122378.adouble2Unfold] at h
      cases b
      · have := congrFun (congrArg (fun p => p.2.1) h) xs
        simp at this
        simp only [amH]; rw [← ih]; exact this
      · have := congrFun (congrArg (fun p => p.2.2) h) xs
        simp at this
        simp only [amH]; rw [← ih]; exact this
