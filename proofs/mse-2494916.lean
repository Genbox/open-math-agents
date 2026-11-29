import OMAStatements.S_mse_2494916

open OMA.S_mse_2494916 Equiv Equiv.Perm

private def swapAt (i j : Fin 5) : P := Equiv.swap i j
private def three : P := swapAt 0 1 * swapAt 1 2
private def double : P := swapAt 0 1 * swapAt 2 3
private def five : P := swapAt 0 1 * swapAt 1 2 * swapAt 2 3 * swapAt 3 4

private theorem shapeList (l : List ℕ) (h : ∀ n ∈ l, 2≤n) (hs : l.sum≤5)
    (he : (-1:ℤˣ)^(l.sum+l.length)=1) :
    l=[] ∨ l=[3] ∨ l=[2,2] ∨ l=[5] := by
  cases l with
  | nil => simp
  | cons a l =>
    have ha : 2 ≤ a := h a (by simp)
    cases l with
    | nil =>
      have hmax : a ≤ 5 := by simpa using hs
      interval_cases a <;> simp_all <;> (have H := congrArg (fun x : ℤˣ => (x:ℤ)) he; norm_num at H)
    | cons b l =>
      have hb : 2 ≤ b := h b (by simp)
      cases l with
      | nil =>
        have hsum : a+b ≤ 5 := by simpa using hs
        have ha' : a ≤ 3 := by omega
        have hb' : b ≤ 3 := by omega
        interval_cases a <;> interval_cases b <;> simp_all <;> (have H := congrArg (fun x : ℤˣ => (x:ℤ)) he; norm_num at H)
      | cons c l =>
        have hc : 2 ≤ c := h c (by simp)
        simp only [List.sum_cons] at hs
        omega

private theorem shape (g : P) (hg : sign g=1) :
    g.cycleType=0 ∨ g.cycleType={3} ∨ g.cycleType={2,2} ∨ g.cycleType={5} := by
  have hs : g.cycleType.sum ≤ 5 := by simpa using sum_cycleType_le g
  have hl : ∀ n ∈ g.cycleType, 2≤n := fun _ hn => two_le_of_mem_cycleType hn
  have he := (sign_of_cycleType g).symm.trans hg
  obtain ⟨l,ha⟩ := Quotient.exists_rep g.cycleType
  change (l : Multiset ℕ)=g.cycleType at ha
  rw [← ha] at hs hl he ⊢
  change l.sum ≤ 5 at hs
  change ∀ n ∈ l, 2≤n at hl
  change (-1:ℤˣ)^(l.sum+l.length)=1 at he
  rcases shapeList l hl hs he with rfl | rfl | rfl | rfl <;> simp <;> decide +kernel

private theorem transfer {g p a b : P} (hc : p.cycleType=g.cycleType)
    (ha : sign a=1) (hb : sign b=1) (hab : a*b*a⁻¹*b⁻¹=p) :
    ∃ a' b' : P, sign a'=1 ∧ sign b'=1 ∧ a'*b'*a'⁻¹*b'⁻¹=g := by
  obtain ⟨u,hu⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr hc)
  refine ⟨u*a*u⁻¹,u*b*u⁻¹,by simp [ha],by simp [hb],?_⟩
  calc
    _ = u*(a*b*a⁻¹*b⁻¹)*u⁻¹ := by group
    _ = g := by rw [hab,hu]

theorem OMA.solution : type_of% @OMA.S_mse_2494916.main := by
  intro g hg
  rcases shape g hg with h | h | h | h
  · apply transfer (p := 1) (a := 1) (b := 1) (by simp [h]) <;> simp
  · have ht : three.cycleType = {3} := by unfold three swapAt; decide +kernel
    exact transfer (ht.trans h.symm) (a := swapAt 1 2 * swapAt 3 4)
      (b := swapAt 0 1 * swapAt 3 4) (by unfold swapAt; decide +kernel)
      (by unfold swapAt; decide +kernel) (by unfold three swapAt; decide +kernel)
  · have ht : double.cycleType = {2,2} := by unfold double swapAt; decide +kernel
    exact transfer (ht.trans h.symm) (a := swapAt 1 2 * swapAt 2 3)
      (b := swapAt 0 2 * swapAt 1 2) (by unfold swapAt; decide +kernel)
      (by unfold swapAt; decide +kernel) (by unfold double swapAt; decide +kernel)
  · have ht : five.cycleType = {5} := by unfold five swapAt; decide +kernel
    exact transfer (ht.trans h.symm) (a := swapAt 2 3 * swapAt 3 4)
      (b := swapAt 0 3 * swapAt 1 2 * swapAt 2 3 * swapAt 3 4)
      (by unfold swapAt; decide +kernel) (by unfold swapAt; decide +kernel)
      (by unfold five swapAt; decide +kernel)