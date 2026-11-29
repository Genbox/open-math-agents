import OMAStatements.S_arxiv_2611_29110

open OMA.S_arxiv_2611_29110

private theorem c₂_cases (a : C₂) : a = 1 ∨ a = neg := by
  change (a.toAdd : ZMod 2) = 0 ∨ a.toAdd = 1
  generalize a.toAdd = i
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem c₂_neg_sq : neg * neg = 1 := by decide

private theorem diagonal_iso {W : Type} [Group W] (z : W) (hz : z * z = 1)
    (hcomm : ∀ w : W, z * w = w * z) :
    Nonempty (((C₂ × W) ⧸ diagonal z) ≃* W) := by
  classical
  have hneg : neg ≠ (1 : C₂) := by decide
  let k : C₂ →* W :=
    { toFun := fun a => if a = 1 then 1 else z
      map_one' := by simp
      map_mul' := by
        intro a b
        rcases c₂_cases a with rfl | rfl <;> rcases c₂_cases b with rfl | rfl <;>
          simp [c₂_neg_sq, hneg, hz] }
  have hk₁ : k 1 = 1 := k.map_one
  have hk₂ : k neg = z := by
    change (if neg = 1 then (1 : W) else z) = z
    exact if_neg hneg
  have hkCommute (a : C₂) (w : W) : k a * w = w * k a := by
    rcases c₂_cases a with rfl | rfl
    · simp
    · rw [hk₂, hcomm]
  let f : (C₂ × W) →* W :=
    { toFun := fun ⟨a, w⟩ => k a * w
      map_one' := by change k 1 * 1 = 1; simp
      map_mul' := by
        rintro ⟨a, x⟩ ⟨b, y⟩
        change k (a * b) * (x * y) = (k a * x) * (k b * y)
        rw [map_mul]
        calc
          (k a * k b) * (x * y) = (k a * (k b * x)) * y := by simp only [mul_assoc]
          _ = (k a * (x * k b)) * y := by rw [hkCommute b x]
          _ = (k a * x) * (k b * y) := by simp only [mul_assoc] }
  have hker : diagonal z = f.ker := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro a (rfl : a = (neg, z))
      change k neg * z = 1
      rw [hk₂, hz]
    · rintro ⟨a, w⟩ hh
      change k a * w = 1 at hh
      rcases c₂_cases a with rfl | rfl
      · have hw : w = 1 := by simpa only [hk₁, one_mul] using hh
        subst w
        exact (diagonal z).one_mem
      · have hw : w = z := mul_left_cancel ((congrArg (· * w) hk₂).symm.trans (hh.trans hz.symm))
        subst w
        exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hs : Function.Surjective f := by
    intro w
    refine ⟨(1, w), ?_⟩
    change k 1 * w = w
    rw [hk₁, one_mul]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hs)⟩

private theorem allNegC_sq (n : ℕ) : allNegC n * allNegC n = 1 := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    change (1 : ZMod 2) + 1 = 0
    decide
  · simp [allNegC]

private theorem allNegC_commute (n : ℕ) (w : WeylC n) :
    allNegC n * w = w * allNegC n := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    change (1 : ZMod 2) + w.left.toAdd i = w.left.toAdd i + 1
    exact add_comm _ _
  · simp [allNegC]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29110.main := by
  intro n _
  refine ⟨diagonal_iso (allNegC n) (allNegC_sq n) (allNegC_commute n), fun h => ?_⟩
  exact diagonal_iso (allNegD n h)
    (Subtype.ext (allNegC_sq n)) (fun w => Subtype.ext (allNegC_commute n w.1))