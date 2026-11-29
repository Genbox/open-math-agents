import OMAStatements.S_mo_77434

open OMA.S_mo_77434

private theorem rotateEnergy (x y c s : ℝ) (h : c^2+s^2=1) :
    (c*x+s*y)^2+(-s*x+c*y)^2 = x^2+y^2 := by
  linear_combination (x^2+y^2)*h

theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hl hr h₁ h₂
  dsimp
  rw [h₁, h₂]
  have he : crossBlock x y z w c s u v = x^2+y^2+z^2+w^2 := by
    unfold crossBlock
    linear_combination
      rotateEnergy (c*x+s*z) (c*y+s*w) u v hr +
      rotateEnergy (-s*x+c*z) (-s*y+c*w) u v hr +
      rotateEnergy x z c s hl + rotateEnergy y w c s hl
  rw [he]
  ring