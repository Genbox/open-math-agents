import OMAStatements.S_arxiv_2610_03550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03550.main := by
  intro Source Target count F H S hS hpos hmod x y heq
  obtain ⟨m, hmS, hm⟩ := hS.exists_gt (max (count H x) (count H y))
  obtain ⟨f, hf, hfm⟩ := hmod m hmS
  have hx : count H x < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hy : count H y < m := lt_of_le_of_lt (le_max_right _ _) hm
  calc
    count H x = count H x % m := (Nat.mod_eq_of_lt hx).symm
    _ = count f x % m := (hfm x).symm
    _ = count f y % m := by rw [heq f hf]
    _ = count H y % m := hfm y
    _ = count H y := Nat.mod_eq_of_lt hy