import OMAStatements.S_mo_431639
import Mathlib

open OMA.S_mo_431639

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have hp (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (lam*s)) (lam*Real.exp (lam*t)) t := by
    have ht : HasDerivAt (fun s : ℝ => lam*s) lam t := by simpa using (hasDerivAt_id t).const_mul lam
    simpa [mul_comm] using ht.exp
  have hn (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-lam*s)) ((-lam)*Real.exp (-lam*t)) t := by
    have ht : HasDerivAt (fun s : ℝ => (-lam)*s) (-lam) t := by simpa using (hasDerivAt_id t).const_mul (-lam)
    simpa [mul_comm] using ht.exp
  have he : deriv (fun t : ℝ => a*Real.exp (lam*t)+b*Real.exp (-lam*t)) =
      fun t => a*(lam*Real.exp (lam*t))+b*((-lam)*Real.exp (-lam*t)) := by
    funext t
    exact (((hp t).const_mul a).add ((hn t).const_mul b)).deriv
  rw [he]
  have hd := (((hp x).const_mul lam).const_mul a).add (((hn x).const_mul (-lam)).const_mul b)
  change HasDerivAt (fun t => a*(lam*Real.exp (lam*t))+b*((-lam)*Real.exp (-lam*t))) _ x at hd
  rw [hd.deriv]
  ring