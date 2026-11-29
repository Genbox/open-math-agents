import OMAStatements.S_arxiv_2609_22364
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_22364.main := by
  intro T h0 h1 h2 rec p hp n
  induction n with
  | zero =>
    intro h
    have : p ∣ 1 := by simpa [h1] using h.2.1
    exact hp.not_dvd_one this
  | succ n ih =>
    intro h
    have ha : p ∣ T (n+1) := by simpa [Nat.add_assoc] using h.1
    have hb : p ∣ T (n+2) := by simpa [Nat.add_assoc] using h.2.1
    have hc : p ∣ T (n+3) := by simpa [Nat.add_assoc] using h.2.2
    have hd := Nat.dvd_sub hc (dvd_add hb ha)
    have he : T (n+3) - (T (n+2) + T (n+1)) = T n := by
      rw [rec n]
      omega
    exact ih ⟨he ▸ hd, ha, hb⟩