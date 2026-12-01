import OMAStatements.S_mo_204356

open OMA.S_mo_204356

theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  intro C
  refine ⟨3*C+1, by omega, ?_⟩
  intro N hN
  constructor
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_Icc] at hz ⊢
    have hn : ((3*C+1 : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have hp : (0 : ℤ) ≤ (3*C+1 : ℕ) := by positivity
    constructor <;> nlinarith [hz.1, hz.2]
  · have hc : (progression (3*C+1)).card ≤ 3 := by
      calc
        _ ≤ (Finset.Icc (-1 : ℤ) 1).card := Finset.card_image_le
        _ = 3 := by norm_num [Int.card_Icc, Int.toNat]
    have hi : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
      rw [Int.card_Icc]
      omega
    rw [hi]
    nlinarith