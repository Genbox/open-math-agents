import OMAStatements.S_mo_198082

private theorem sumBound {X : Type} [DecidableEq X] (f : Finset X → ℝ)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B,
      f (insert x B) - f B ≤ f (insert x A) - f A)
    (S O : Finset X) (M : ℝ) (hm : 0 ≤ M)
    (h : ∀ x, f (insert x S) - f S ≤ M) :
    f (S ∪ O) - f S ≤ (O.card : ℝ) * M := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert a O ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, Finset.union_insert]
    have hg : f (insert a (S ∪ O)) - f (S ∪ O) ≤ M := by
      by_cases hmem : a ∈ S ∪ O
      · simpa [Finset.insert_eq_of_mem hmem] using hm
      · exact (dr S (S ∪ O) Finset.subset_union_left a hmem).trans (h a)
    nlinarith only [ih,hg]

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hkr' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let q : ℝ := 1 - 1/(k : ℝ)
  have hq : 0 ≤ q := by
    dsimp [q]
    exact sub_nonneg.mpr ((div_le_iff₀ hkr).mpr (by simpa using hkr'))
  have hgap (i : ℕ) : f O - f (S i) ≤ (k : ℝ) * (f (S (i+1)) - f (S i)) := by
    have hS : S i ⊆ S (i+1) := by rw [step]; exact Finset.subset_insert _ _
    have hM : 0 ≤ f (S (i+1)) - f (S i) := sub_nonneg.mpr (mf hS)
    have hu := sumBound f dr (S i) O _ hM (best i)
    have ho := mf (show O ⊆ S i ∪ O from Finset.subset_union_right)
    have hcard : (O.card : ℝ) ≤ k := by exact_mod_cast hc
    have hm := mul_le_mul_of_nonneg_right hcard hM
    linarith
  have hrec (i : ℕ) : f O - f (S (i+1)) ≤ q * (f O - f (S i)) := by
    have h : (f O-f (S i))/(k : ℝ) ≤ f (S (i+1))-f (S i) :=
      (div_le_iff₀ hkr).mpr (by linarith only [hgap i])
    dsimp [q]
    rw [sub_mul, one_mul, one_div_mul_eq_div]
    linarith
  have hr (i : ℕ) : f O - f (S i) ≤ q^i * (f O - f (S 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ ≤ q * (f O-f (S i)) := hrec i
        _ ≤ q * (q^i * (f O-f (S 0))) := mul_le_mul_of_nonneg_left ih hq
        _ = _ := by rw [pow_succ]; ring
  refine ⟨hr, ?_⟩
  intro h0
  have h := hr k
  rw [h0,sub_zero] at h
  change (1-q^k)*f O ≤ f (S k)
  nlinarith only [h]