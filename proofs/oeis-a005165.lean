import OMAStatements.S_oeis_a005165
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
Direct alternating-factorial invariant for the four-step certificate.
The original bridge was by Genbox, with subsequent shortenings by eltociear
and FAZuH. The fused updates and block residues are from follperson's proof.
At each boundary j we certify a(j) ≡ (j+1)! v modulo 3612703.
-/
namespace AltCert
open OMA.S_oeis_a005165

def p : Nat := 3612703
def pair (k v : Nat) := k*(k-1)*v+(p+2-k)
def run (v base : Nat) : Nat → Nat
  | 0 => v
  | f+1 =>
    let k := base+4*f+5
    match pair (k-2) (pair k v) % p with
    | 0 => run 0 base f
    | w+1 => run (w+1) base f

def P (j v : ℕ) := a j ≡ (j+1).factorial * v [MOD p]

lemma sum (j : ℕ) : a (j+1) + a j = (j+1).factorial := by
  have b : a j ≤ j.factorial := by
    cases j with
    | zero => simp [a]
    | succ k => exact Nat.sub_le _ _
  rw [a, Nat.sub_add_cancel (b.trans (Nat.factorial_le (by omega)))]

lemma lift (j v : ℕ) (b : j+3 ≤ p) (h : P j (pair (j+3) v)) : P (j+2) v := by
  unfold P at *
  apply Nat.ModEq.add_right_cancel' (j+1).factorial
  have e : a (j+2) + (j+1).factorial = (j+2).factorial + a j := by
    have h₁ := sum j
    have h₂ : a (j+2) + a (j+1) = (j+2).factorial := sum (j+1)
    omega
  rw [e]
  apply (h.add_left (j+2).factorial).trans
  have d : j+2+(p+2-(j+3)) = p+1 := by omega
  rw [Nat.factorial_succ (j+2), Nat.factorial_succ (j+1), pair, show j+3-1=j+2 by rfl]
  generalize (j+1).factorial = x
  have eq : (j+2)*x + x*((j+3)*(j+2)*v+(p+2-(j+3))) =
      p*x + ((j+3)*((j+2)*x)*v + x) := by
    calc
      _ = (j+2+(p+2-(j+3)))*x + (j+3)*((j+2)*x)*v := by ring
      _ = _ := by rw [d]; ring
  rw [eq]
  exact Nat.ModEq.modulus_mul_add

lemma block {j w : ℕ} (f v : ℕ) (h : P j w)
    (b : j+4*f+1 ≤ p) (e : run v j f = w) : P (j+4*f) v := by
  subst w
  induction f generalizing v with
  | zero => exact h
  | succ f ih =>
    let k := j+4*f+5
    let u := pair (k-2) (pair k v)
    have r : run v j (f+1) = run (u%p) j f := by
      rw [run]
      change (match u%p with | 0 => run 0 j f | w+1 => run (w+1) j f) = _
      cases u%p <;> rfl
    rw [r] at h
    have low := ih _ (by omega) h
    have m : P (j+4*f) u := Nat.ModEq.trans low ((Nat.mod_modEq u p).mul_left _)
    rw [show j+4*(f+1) = j+4*f+2+2 by omega]
    exact lift _ _ (by omega) (lift _ _ (by omega) m)

lemma c0 : P 2 3010586 := by unfold P Nat.ModEq; decide +kernel

lemma c1 : P 12702 602332 :=
  block 3175 602332 c0 (by decide) (by decide +kernel)

lemma c2 : P 112702 3158315 :=
  block 25000 3158315 c1 (by decide) (by decide +kernel)

lemma c3 : P 212702 1108578 :=
  block 25000 1108578 c2 (by decide) (by decide +kernel)

lemma c4 : P 312702 2912578 :=
  block 25000 2912578 c3 (by decide) (by decide +kernel)

lemma c5 : P 412702 1881747 :=
  block 25000 1881747 c4 (by decide) (by decide +kernel)

lemma c6 : P 512702 1807051 :=
  block 25000 1807051 c5 (by decide) (by decide +kernel)

lemma c7 : P 612702 926012 :=
  block 25000 926012 c6 (by decide) (by decide +kernel)

lemma c8 : P 712702 3507888 :=
  block 25000 3507888 c7 (by decide) (by decide +kernel)

lemma c9 : P 812702 811174 :=
  block 25000 811174 c8 (by decide) (by decide +kernel)

lemma c10 : P 912702 1597096 :=
  block 25000 1597096 c9 (by decide) (by decide +kernel)

lemma c11 : P 1012702 1662583 :=
  block 25000 1662583 c10 (by decide) (by decide +kernel)

lemma c12 : P 1112702 2576823 :=
  block 25000 2576823 c11 (by decide) (by decide +kernel)

lemma c13 : P 1212702 2338223 :=
  block 25000 2338223 c12 (by decide) (by decide +kernel)

lemma c14 : P 1312702 2591483 :=
  block 25000 2591483 c13 (by decide) (by decide +kernel)

lemma c15 : P 1412702 740722 :=
  block 25000 740722 c14 (by decide) (by decide +kernel)

lemma c16 : P 1512702 3260106 :=
  block 25000 3260106 c15 (by decide) (by decide +kernel)

lemma c17 : P 1612702 2697019 :=
  block 25000 2697019 c16 (by decide) (by decide +kernel)

lemma c18 : P 1712702 2341968 :=
  block 25000 2341968 c17 (by decide) (by decide +kernel)

lemma c19 : P 1812702 809558 :=
  block 25000 809558 c18 (by decide) (by decide +kernel)

lemma c20 : P 1912702 1853625 :=
  block 25000 1853625 c19 (by decide) (by decide +kernel)

lemma c21 : P 2012702 2170859 :=
  block 25000 2170859 c20 (by decide) (by decide +kernel)

lemma c22 : P 2112702 1811066 :=
  block 25000 1811066 c21 (by decide) (by decide +kernel)

lemma c23 : P 2212702 2387298 :=
  block 25000 2387298 c22 (by decide) (by decide +kernel)

lemma c24 : P 2312702 2386054 :=
  block 25000 2386054 c23 (by decide) (by decide +kernel)

lemma c25 : P 2412702 972864 :=
  block 25000 972864 c24 (by decide) (by decide +kernel)

lemma c26 : P 2512702 3192777 :=
  block 25000 3192777 c25 (by decide) (by decide +kernel)

lemma c27 : P 2612702 2236892 :=
  block 25000 2236892 c26 (by decide) (by decide +kernel)

lemma c28 : P 2712702 2689206 :=
  block 25000 2689206 c27 (by decide) (by decide +kernel)

lemma c29 : P 2812702 3081987 :=
  block 25000 3081987 c28 (by decide) (by decide +kernel)

lemma c30 : P 2912702 901423 :=
  block 25000 901423 c29 (by decide) (by decide +kernel)

lemma c31 : P 3012702 972626 :=
  block 25000 972626 c30 (by decide) (by decide +kernel)

lemma c32 : P 3112702 3031386 :=
  block 25000 3031386 c31 (by decide) (by decide +kernel)

lemma c33 : P 3212702 2235859 :=
  block 25000 2235859 c32 (by decide) (by decide +kernel)

lemma c34 : P 3312702 1692390 :=
  block 25000 1692390 c33 (by decide) (by decide +kernel)

lemma c35 : P 3412702 435762 :=
  block 25000 435762 c34 (by decide) (by decide +kernel)

lemma c36 : P 3512702 3562654 :=
  block 25000 3562654 c35 (by decide) (by decide +kernel)

lemma c37 : P 3612702 1 :=
  block 25000 1 c36 (by decide) (by decide +kernel)

lemma finish (j : ℕ) (h : P j 1) : p ∣ a (j+1) := by
  apply Nat.modEq_zero_iff_dvd.mp
  unfold P at h
  rw [Nat.mul_one] at h
  apply Nat.ModEq.add_right_cancel' (a j)
  rw [sum, Nat.zero_add]
  exact h.symm

end AltCert

open AltCert in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005165.main) := by
  intro h
  exact Nat.not_lt_of_ge (Nat.minFac_le_of_dvd (by decide : 2 ≤ p) (finish _ c37))
    (h (3612702+1) (by decide))
