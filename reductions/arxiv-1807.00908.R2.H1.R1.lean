import OMAReductions.R_arxiv_1807_00908_R2
/-!
# Weighted bounds for cycles and excursions of the accelerated map

Credit: @Genbox

Combine each odd step with its first two forced halvings. Give even
steps weight 225 and odd steps weight 250. Their product over k steps
has sum 950^k on every progression of 4^k terms with odd difference.
On the other hand, the geometric mean per step on a path above 2
ending at least as high as it started is at least 238. The gap
between 238 and 950/4 bounds the length of a simple cycle in a box
and forces many excursions on an injective orbit.
-/
namespace OMA.R_arxiv_1807_00908_R2_H1_R1
open Finset Function OMA.S_arxiv_1807_00908

/-- Exclude simple cycles above 2 satisfying the length bound at every scale. -/
def H1 : Prop :=
  let g (x : ℕ) := if x % 2 = 0 then x / 2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4
  ∀ y p : ℕ, 0 < p → (∀ i, 3 ≤ g^[i] y) →
    Set.InjOn (fun i => g^[i] y) (↑(range p) : Set ℕ) →
    (∀ k : ℕ, (∀ i < p, g^[i] y < 4^k) → p * 238^k ≤ 950^k) →
    g^[p] y ≠ y

/-- Find a scale and a finite sample with sufficiently few excursions. -/
def H2 : Prop :=
  let g (x : ℕ) := if x % 2 = 0 then x / 2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4
  ∀ n : ℕ, n % 8 = 3 → n % 64 ∉ ([5,13,51,59] : List ℕ) →
    n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ) →
    (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) →
    ∃ k N : ℕ, 0 < k ∧
      950^k + ((range N).filter (fun j => 4^k ≤ g^[k*j] n)).card * 250^k < N * 238^k

lemma simple (g : ℕ → ℕ) (y : ℕ) (h : ∃ p : ℕ, 0 < p ∧ g^[p] y = y) :
    ∃ p : ℕ, 0 < p ∧ g^[p] y = y ∧
      Set.InjOn (fun i => g^[i] y) (↑(range p) : Set ℕ) := by
  classical
  let p := Nat.find h
  obtain ⟨hp,hr⟩ := Nat.find_spec h
  change g^[p] y = y at hr
  have ord (i j : ℕ) (hj : j < p) (e : g^[i] y = g^[j] y) : j ≤ i := by
    by_contra! hlt
    have r : g^[j-i] y = y := by
      rw [← hr,← iterate_add_apply,show j-i+p=p-i+j by omega,iterate_add_apply,
        ← e,← iterate_add_apply,Nat.sub_add_cancel (by omega)]
    have hh : p ≤ j-i := Nat.find_min' h ⟨by omega,r⟩
    omega
  refine ⟨p,hp,hr,?_⟩
  intro i hi j hj e
  exact le_antisymm (ord j i (mem_range.mp hi) e.symm) (ord i j (mem_range.mp hj) e)

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → OMA.R_arxiv_1807_00908_R2.H1 := by
  let g (x : ℕ) := if x % 2 = 0 then x / 2 else if x % 4 = 1 then (7*x+1)/4 else (7*x-1)/4
  let wt (x : ℕ) := if x % 2 = 0 then 225 else 250
  let W (x k : ℕ) := ∏ i ∈ range k, wt (g^[i] x)
  have W_succ (x k : ℕ) : W x (k+1) = wt x * W (g x) k := by
    unfold W
    rw [prod_range_succ']
    simp [Function.iterate_succ_apply,mul_comm]

  have pair_sum (f : ℕ → ℕ) (n : ℕ) : ∑ i ∈ range (2*n), f i =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
      omega

  have scale_even (a b k i : ℕ) (ha : a%2=0) :
      W (a+b*(2*i)) (k+1) = 225 * W (a/2+b*i) k := by
    have he : a+b*(2*i) = a+2*(b*i) := by ring
    rw [he,W_succ,show wt (a+2*(b*i))=225 by unfold wt;split <;> omega,
      show g (a+2*(b*i))=a/2+b*i by unfold g;split_ifs <;> omega]

  have scale_odd (a b k i : ℕ) (ha : a%2≠0) :
      W (a+b*(4*i)) (k+1) = 250 * W (g a+(7*b)*i) k := by
    have he : a+b*(4*i) = a+4*(b*i) := by ring
    rw [he,W_succ,show wt (a+4*(b*i))=250 by unfold wt;split <;> omega,
      show (7*b)*i = 7*(b*i) by ring,
      show g (a+4*(b*i))=g a+7*(b*i) by unfold g;split_ifs <;> omega]

  have mass (k a b : ℕ) (hb : b%2=1) :
      ∑ i ∈ range (4^k), W (a+b*i) k = 950^k := by
    induction k generalizing a b with
    | zero => simp [W]
    | succ k ih =>
      have even (x : ℕ) (hx : x%2=0) :
          ∑ i ∈ range (2*4^k), W (x+b*(2*i)) (k+1) = 225*(950^k+950^k) := by
        simp_rw [scale_even x b k _ hx]
        rw [← mul_sum,two_mul,sum_range_add,ih _ _ hb]
        simp_rw [mul_add,← add_assoc]
        rw [ih _ _ hb]
      have odd (x : ℕ) (hx : x%2≠0) :
          ∑ i ∈ range (2*4^k), W (x+b*(2*i)) (k+1) = 250*950^k+250*950^k := by
        have hh : (7*b)%2=1 := by omega
        rw [pair_sum]
        have h1 (i : ℕ) : 2*(2*i)=4*i := by omega
        have h2 (i : ℕ) : x+b*(2*(2*i+1)) = x+2*b+b*(4*i) := by ring
        simp_rw [h1,h2,scale_odd x b k _ hx,scale_odd (x+2*b) b k _ (by omega)]
        rw [← mul_sum,← mul_sum,ih _ _ hh,ih _ _ hh]
      rw [pow_succ',show 4*4^k = 2*(2*4^k) by omega,pair_sum]
      have he (i : ℕ) : a+b*(2*i+1)=a+b+b*(2*i) := by ring
      simp_rw [he]
      by_cases ha : a%2=0
      · rw [even a ha,odd (a+b) (by omega),pow_succ];ring
      · rw [odd a ha,even (a+b) (by omega),pow_succ];ring

  have action (x : ℕ) (hx : 3 ≤ x) :
      g x * 238^12 ≤ x * wt x ^ 12 := by
    by_cases he : x%2=0
    · have hh : 2*g x = x := by simp [g,he];omega
      rw [show wt x = 225 by simp [wt,he]]
      omega
    · have hh : 5*g x ≤ 9*x := by unfold g;split_ifs <;> omega
      rw [show wt x = 250 by simp [wt,he]]
      omega

  have along (x : ℕ) (hx : ∀ i, 3 ≤ g^[i] x) (k : ℕ) :
      g^[k] x * (238^k)^12 ≤ x * W x k ^ 12 := by
    induction k with
    | zero => simp [W]
    | succ k ih =>
      have he : W x (k+1) = W x k * wt (g^[k] x) := prod_range_succ _ _
      rw [he,mul_pow,iterate_succ_apply',pow_succ 238,mul_pow]
      calc
        _ = g (g^[k] x) * 238^12 * (238^k)^12 := by ring
        _ ≤ g^[k] x * wt (g^[k] x)^12 * (238^k)^12 :=
          Nat.mul_le_mul_right _ (action _ (hx k))
        _ = g^[k] x * (238^k)^12 * wt (g^[k] x)^12 := by ring
        _ ≤ _ := by rw [← mul_assoc x];exact Nat.mul_le_mul_right _ ih

  have concat (x k N : ℕ) :
      W x (k*N) = ∏ j ∈ range N, W (g^[k*j] x) k := by
    induction N with
    | zero => simp [W]
    | succ n ih =>
      rw [Nat.mul_succ,prod_range_succ,← ih]
      unfold W
      rw [prod_range_add]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [add_comm (k*n),iterate_add_apply]

  have avg (z : ℕ → ℕ) (N c : ℕ) (hN : 0 < N)
      (h : c^N ≤ ∏ i ∈ range N, z i) : N*c ≤ ∑ i ∈ range N, z i := by
    have hn : (0:ℝ) < N := by positivity
    have hg := Real.geom_mean_le_arith_mean (range N) (fun _ => 1)
      (fun i => (z i : ℝ)) (by simp) (by simpa) (by intros;positivity)
    simp only [Real.rpow_one, sum_const,card_range,nsmul_eq_mul,mul_one,one_mul] at hg
    have hr : (c:ℝ)^N ≤ ∏ i ∈ range N, (z i:ℝ) := by exact_mod_cast h
    have ha := (Real.rpow_le_rpow (by positivity) hr (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans hg
    rw [Real.pow_rpow_inv_natCast (by positivity) hN.ne',le_div_iff₀ hn,mul_comm] at ha
    exact_mod_cast ha


  have small (k : ℕ) (s : Finset ℕ) (u : ℕ → ℕ)
      (hi : Set.InjOn u (↑s : Set ℕ)) (hs : ∀ i ∈ s, u i < 4^k) :
      ∑ i ∈ s, W (u i) k ≤ 950^k := by
    have hm := mass k 0 1 (by decide)
    simp only [one_mul,zero_add] at hm
    rw [← hm]
    have sub : s.image u ⊆ range (4^k) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (hs j hj)
    have hl := sum_le_sum_of_subset_of_nonneg (f:=fun i => W i k) sub
      (by intros; exact Nat.zero_le _)
    rw [sum_image hi] at hl
    exact hl

  have lower (x n : ℕ) (hx : ∀ i, 3 ≤ g^[i] x) (hn : x ≤ g^[n] x) :
      238^n ≤ W x n := by
    have he := (Nat.mul_le_mul_right ((238^n)^12) hn).trans (along x hx n)
    have h0 : 3 ≤ x := hx 0
    exact le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (by positivity)
      (Nat.le_of_mul_le_mul_left he (by omega))

  have density (x k N : ℕ) (hx : 3 ≤ x) (hN : 0 < N)
      (hn : ∀ i, x ≤ g^[i] x)
      (hd : Injective (fun j => g^[k*j] x)) :
      N * 238^k ≤ 950^k + ((range N).filter (fun j => 4^k ≤ g^[k*j] x)).card * 250^k := by
    have hw := lower x (k*N) (fun i => hx.trans (hn i)) (hn _)
    rw [pow_mul,concat] at hw
    refine (avg (fun j => W (g^[k*j] x) k) N _ hN hw).trans ?_
    rw [← sum_filter_add_sum_filter_not (range N) (fun j => 4^k ≤ g^[k*j] x),add_comm]
    refine Nat.add_le_add (small k _ (fun j => g^[k*j] x) hd.injOn
      (fun j hj => lt_of_not_ge (mem_filter.mp hj).2)) ?_
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    unfold W
    rw [show 250^k = ∏ _i ∈ range k, (250:ℕ) by simp]
    apply prod_le_prod (by intros; omega)
    intro j _
    unfold wt
    split <;> omega

  have cycle (x p : ℕ) (hp : 0 < p) (hr : g^[p] x = x)
      (hx : ∀ i, 3 ≤ g^[i] x)
      (hd : Set.InjOn (fun i => g^[i] x) (↑(range p) : Set ℕ))
      (k : ℕ) (hb : ∀ i < p, g^[i] x < 4^k) : p * 238^k ≤ 950^k := by
    have eq (m : ℕ) : ∏ i ∈ range p, W (g^[i] x) m = (W x p)^m := by
      induction m with
      | zero => simp [W]
      | succ m ih =>
        have sh : (∏ i ∈ range p, W (g^[i+1] x) m) = ∏ i ∈ range p, W (g^[i] x) m := by
          have h := prod_range_succ' (fun i => W (g^[i] x) m) p
          rw [prod_range_succ,hr,iterate_zero_apply] at h
          exact mul_right_cancel₀ (by unfold W;apply ne_of_gt;apply prod_pos;intros;unfold wt;split <;> decide) h.symm
        simp_rw [W_succ,← iterate_succ_apply']
        rw [prod_mul_distrib,sh,ih,pow_succ']
    refine le_trans (avg (fun i => W (g^[i] x) k) p (238^k) hp ?_)
      (small k _ _ hd (fun i hi => hb i (mem_range.mp hi)))
    rw [eq,← pow_mul,mul_comm k,pow_mul]
    exact Nat.pow_le_pow_left (lower x p hx hr.ge) _

  have reach (n i : ℕ) : ∃ t, f^[t] n = g^[i] n := by
    induction i with
    | zero => exact ⟨0,rfl⟩
    | succ i ih =>
      obtain ⟨t,ht⟩ := ih
      rw [iterate_succ_apply']
      generalize hy : g^[i] n = y at *
      by_cases h : y%2=0
      · refine ⟨1+t,?_⟩
        rw [iterate_add_apply,ht,iterate_one]
        unfold g f
        split_ifs <;> omega
      · refine ⟨3+t,?_⟩
        rw [iterate_add_apply,ht]
        apply OMA.R_arxiv_1807_00908_R2.odd4
        unfold g f
        split_ifs <;> omega

  intro hcy hexc n h8 h64 h343 h7
  have hn : 3 ≤ n := by omega
  by_contra hbad
  have pos (i : ℕ) : 0 < g^[i] n := by
    induction i with
    | zero => simpa using (show 0 < n by omega)
    | succ i ih =>
      rw [iterate_succ_apply']
      generalize g^[i] n = z at *
      unfold g
      split_ifs <;> omega
  have floorN (i : ℕ) : n ≤ g^[i] n := by
    by_contra! h
    obtain ⟨t,ht⟩ := reach n i
    exact hbad ⟨_,pos i,h,t,0,ht⟩
  have never (i j : ℕ) (h : i < j) : g^[i] n ≠ g^[j] n := by
    intro he
    let y := g^[i] n
    have hy (a : ℕ) : 3 ≤ g^[a] y := by
      unfold y
      rw [← iterate_add_apply]
      exact hn.trans (floorN _)
    have ret : g^[j-i] y = y := by
      unfold y
      rw [← iterate_add_apply,Nat.sub_add_cancel h.le,he]
    obtain ⟨p,hp,hr,hd⟩ := simple g y ⟨j-i,by omega,ret⟩
    exact hcy y p hp hy hd (cycle y p hp hr hy hd) hr
  obtain ⟨k,N,hk,hlt⟩ := hexc n h8 h64 h343 h7
  have hnz : 0 < N := by
    by_contra! hz
    simp [show N = 0 by omega] at hlt
  have inj : Injective (fun j => g^[k*j] n) := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (never _ _ (Nat.mul_lt_mul_of_pos_left h hk) he).elim
    · exact h
    · exact (never _ _ (Nat.mul_lt_mul_of_pos_left h hk) he.symm).elim
  exact (Nat.not_lt_of_ge (density n k N hn hnz floorN inj)) hlt

end OMA.R_arxiv_1807_00908_R2_H1_R1
