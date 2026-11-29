import OMAStatements.S_arxiv_2611_20497
import Mathlib

private theorem cubic_tangent {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x^6 + 3*x^5*(u-x) ≤ (x*u)^3 := by
  have h : 0 ≤ x^3*(u-x)^2*(u+2*x) :=
    mul_nonneg (mul_nonneg (pow_nonneg hx _) (sq_nonneg _)) (by positivity)
  nlinarith only [h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_20497.main := by
  intro x y u v hx hy hu hv hxy huv
  let h := 1-x*u-y*v
  let d := x^2-y^2
  let e := x*v-y*u
  let A := x^6+y^6
  have hh : 0 ≤ h := by
    dsimp [h]
    nlinarith only [hxy, huv, sq_nonneg (x-u), sq_nonneg (y-v)]
  have heq : (1-h)^2+e^2=1 := by
    calc
      _ = (x^2+y^2)*(u^2+v^2) := by dsimp [h,e]; ring
      _ = 1 := by rw [hxy,huv,one_mul]
  have he2 : e^2 ≤ 2*h := by nlinarith only [heq,sq_nonneg h]
  have hA : A ≤ 1 := by
    have he' : A = 1-3*x^2*y^2 := by
      dsimp [A]
      linear_combination ((x^2+y^2)^2+(x^2+y^2)+1-3*x^2*y^2)*hxy
    rw [he']
    nlinarith only [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have hAd : 4*A-1 = 3*d^2 := by
    dsimp [A,d]
    linear_combination (4*(x^2+y^2)^2+(x^2+y^2)+1-12*x^2*y^2)*hxy
  have h1 : u-x = -x*h-y*e := by
    dsimp [h,e]
    linear_combination -u*hxy
  have h2 : v-y = -y*h+x*e := by
    dsimp [h,e]
    linear_combination -v*hxy
  have hd : x^4-y^4=d := by
    dsimp [d]
    linear_combination (x^2-y^2)*hxy
  have hdecomp : x^5*(u-x)+y^5*(v-y) = -A*h-x*y*d*e := by
    calc
      _ = x^5*(-x*h-y*e)+y^5*(-y*h+x*e) := by rw [← h1, ← h2]
      _ = -A*h-x*y*(x^4-y^4)*e := by dsimp [A]; ring
      _ = _ := by rw [hd]
  have hxy' : x*y ≤ 1/2 := by nlinarith only [hxy,sq_nonneg (x-y)]
  have hcross : x*y*d*e ≤ |d| * |e| / 2 := by
    calc
      _ = (x*y)*(d*e) := by ring
      _ ≤ (x*y)* (|d| * |e|) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hx hy)
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ _ := by
        have h' := mul_le_mul_of_nonneg_right hxy' (mul_nonneg (abs_nonneg d) (abs_nonneg e))
        linarith
  have hyoung : 6*(|d| * |e|) ≤ 2*d^2+(9/2)*e^2 := by
    have hs := sq_nonneg (2 * |d| - 3 * |e|)
    have hds : |d| ^ 2=d^2 := sq_abs d
    have hes : |e| ^ 2=e^2 := sq_abs e
    nlinarith only [hs,hds,hes]
  have hAh : A*h ≤ h := by simpa using mul_le_mul_of_nonneg_right hA hh
  change d^2 ≤ 21*h + 4*((x*u)^3+(y*v)^3)-1
  nlinarith only [cubic_tangent hx hu, cubic_tangent hy hv, hdecomp, hAd, hAh, hcross, hyoung, he2]