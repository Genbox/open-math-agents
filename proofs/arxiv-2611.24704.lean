import OMAStatements.S_arxiv_2611_24704

open OMA.S_arxiv_2611_24704 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_24704.main := by
  intro ι _ A π d hA hd
  let B := transformMatrix π d A
  let T := transformVector π d
  let U (z : ι → ℝ) (i : ι) := z (π.symm i) / d (π.symm i)
  change Reciprocal B ∧ (Consistent A → Consistent B) ∧
    ∀ z, Efficient B z ↔ ∃ w, Efficient A w ∧ z = T w
  have hTU (z : ι → ℝ) : T (U z) = z := by
    funext i
    simp [T, U, transformVector, mul_div_cancel₀, ne_of_gt (hd i)]
  have hUT (w : ι → ℝ) : U (T w) = w := by
    funext i
    simp [T, U, transformVector, mul_div_cancel_left₀, ne_of_gt (hd (π.symm i))]
  have hTinj : Function.Injective T := fun a b h => by simpa only [hUT] using congrArg U h
  have hTpos (w : ι → ℝ) (h : ∀ i, 0 < w i) : ∀ i, 0 < T w i :=
    fun i => mul_pos (hd i) (h (π i))
  have hUpos (z : ι → ℝ) (h : ∀ i, 0 < z i) : ∀ i, 0 < U z i :=
    fun i => div_pos (h (π.symm i)) (hd _)
  have hError (w : ι → ℝ) (hw : ∀ i, 0 < w i) (i j : ι) :
      |B i j - T w i / T w j| = (d i / d j) * |A (π i) (π j) - w (π i) / w (π j)| := by
    have hratio : T w i / T w j = (d i / d j) * (w (π i) / w (π j)) := by
      dsimp [T, transformVector]
      field_simp
    change |(d i / d j) * A (π i) (π j) - T w i / T w j| = _
    rw [hratio, ← mul_sub, abs_mul, abs_of_pos (div_pos (hd i) (hd j))]
  have hDom (v w : ι → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
      Dominates B (T v) (T w) ↔ Dominates A v w := by
    constructor
    · intro h i j
      have he := h (π.symm i) (π.symm j)
      rw [hError v hv, hError w hw] at he
      have := (mul_le_mul_iff_right₀ (div_pos (hd (π.symm i)) (hd (π.symm j)))).mp he
      simpa only [Equiv.apply_symm_apply] using this
    · intro h i j
      rw [hError v hv, hError w hw]
      exact (mul_le_mul_iff_right₀ (div_pos (hd i) (hd j))).mpr (h (π i) (π j))
  have hEff (w : ι → ℝ) (hw : ∀ i, 0 < w i) : Efficient A w ↔ Efficient B (T w) := by
    constructor
    · intro h
      refine ⟨hTpos w hw, ?_⟩
      intro z hz hdom
      have hd' : Dominates B (T (U z)) (T w) := by rwa [hTU]
      obtain ⟨t, ht, hprop⟩ :=
        h.2 (U z) (hUpos z hz) ((hDom _ _ (hUpos z hz) hw).mp hd')
      refine ⟨t, ht, fun i => ?_⟩
      calc
        z i = T (U z) i := (congrFun (hTU z) i).symm
        _ = t * T w i := by change d i * U z (π i) = t * (d i * w (π i)); rw [hprop]; ring
    · intro h
      refine ⟨hw, ?_⟩
      intro v hv hdom
      obtain ⟨t, ht, hprop⟩ :=
        h.2 (T v) (hTpos v hv) ((hDom v w hv hw).mpr hdom)
      have he : T v = T (fun i => t * w i) := by
        funext i
        rw [hprop]
        change t * (d i * w (π i)) = d i * (t * w (π i))
        ring
      exact ⟨t, ht, congrFun (hTinj he)⟩
  refine ⟨⟨fun i j => mul_pos (div_pos (hd i) (hd j)) (hA.1 _ _), ?_⟩, ?_, ?_⟩
  · intro i j
    change (d i / d j * A (π i) (π j)) * (d j / d i * A (π j) (π i)) = 1
    calc
      _ = (d i / d j * (d j / d i)) * (A (π i) (π j) * A (π j) (π i)) := by ring
      _ = 1 := by rw [hA.2]; field_simp [ne_of_gt (hd i), ne_of_gt (hd j)]
  · intro h i j k
    change (d i / d j * A (π i) (π j)) * (d j / d k * A (π j) (π k)) =
      d i / d k * A (π i) (π k)
    calc
      _ = (d i / d j * (d j / d k)) * (A (π i) (π j) * A (π j) (π k)) := by ring
      _ = _ := by rw [h]; congr 1; field_simp [ne_of_gt (hd j), ne_of_gt (hd k)]
  · intro z
    constructor
    · intro h
      have ht : Efficient B (T (U z)) := by rwa [hTU]
      exact ⟨U z, (hEff _ (hUpos z h.1)).mpr ht, (hTU z).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hEff w hw.1).mp hw