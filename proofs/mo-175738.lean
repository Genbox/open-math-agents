import OMAStatements.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have hd : ∀ z : ZMod 4 × ZMod 2, z+z=0 ∨ z+z=(2,0) := by decide +kernel
  have htwo : ((2,0) : ZMod 4 × ZMod 2) = (1,0)+(1,0) := by decide +kernel
  have hf : f (2,0) = f (1,0)+f (1,0) := by rw [htwo, map_add]
  have hn : f (2,0) ≠ 0 := by
    intro h
    have hzero : f (0 : ZMod 4 × ZMod 2) = 0 := map_zero f
    have eq := f.injective (h.trans hzero.symm)
    have : ((2,0) : ZMod 4 × ZMod 2) ≠ 0 := by decide +kernel
    exact this eq
  rcases hd (f (1,0)) with h | h
  · exact False.elim (hn (hf.trans h))
  · exact hf.trans h