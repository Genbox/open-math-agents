import OMAStatements.S_arxiv_2610_15849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15849.main := by
  intro n k r hk
  constructor
  · intro hr
    induction r with
    | zero => simp [Nat.descFactorial_zero, Nat.ModEq]
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      apply Nat.ModEq.mul
      · change (n+k-r)%k = (n-r)%k
        have he : n+k-r = (n-r)+k := by omega
        rw [he]
        simp
      · exact ih (by omega)
  · intro hnr hr
    rw [Nat.descFactorial_eq_prod_range]
    have hd := Finset.dvd_prod_of_mem (fun i : ℕ => n+k-i) (Finset.mem_range.mpr hnr)
    have he : n+k-n = k := by omega
    simpa [he] using hd