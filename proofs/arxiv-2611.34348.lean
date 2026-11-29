import OMAStatements.S_arxiv_2611_34348

namespace OMA.S_arxiv_2611_34348

private theorem availableColor {n : ℕ} {C : Type} [LinearOrder C]
    (d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → Finset C) (r f : Fin n → C) (I : Finset (Fin n))
    (hdegree : ∀ v, (earlierNeighbors G v).card ≤ d)
    (hsize : ∀ v, (L v).card = d + 2)
    (hgood : ∀ v ∈ I, IsGood G L r v) (hpre : ∀ v ∈ I, f v = r v)
    (v : Fin n) :
    ∃ c ∈ L v, ∀ u, G.Adj v u → (u < v ∨ u ∈ I) → c ≠ f u := by
  classical
  let early := (earlierNeighbors G v).image f
  let late := (I.filter fun u => v < u ∧ G.Adj v u ∧ r u ∈ L v).image r
  have hearly : early.card ≤ d := Finset.card_image_le.trans (hdegree v)
  have hlate : late.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hxI, hxv, hxadj, hxcolor⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyI, hyv, hyadj, hycolor⟩ := Finset.mem_filter.mp hy
    exact le_antisymm
      (hgood x hxI v hxv hxadj.symm hxcolor _ hycolor)
      (hgood y hyI v hyv hyadj.symm hycolor _ hxcolor)
  have hblocked : (early ∪ late).card < (L v).card := by
    have hunion := Finset.card_union_le early late
    rw [hsize]
    omega
  obtain ⟨c, hc, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hblocked
  refine ⟨c, hc, ?_⟩
  intro u hadj hu heq
  by_cases huv : u < v
  · exact hfree (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hadj⟩, heq.symm⟩))
  · have huI := hu.resolve_left huv
    have hvu : v < u :=
      lt_of_le_of_ne (le_of_not_gt huv) (G.ne_of_adj hadj)
    have hrc : r u = c := (hpre u huI).symm.trans heq.symm
    exact hfree (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨huI, hvu, hadj, hrc.symm ▸ hc⟩, hrc⟩))

end OMA.S_arxiv_2611_34348

open OMA.S_arxiv_2611_34348 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34348.main := by
  intro n C _ d G _ L r I hdegree hsize hgood hindep
  classical
  let assigned (t : ℕ) (v : Fin n) : Prop := v ∈ I ∨ v.val < t
  have build (t : ℕ) (ht : t ≤ n) : ∃ f : Fin n → C,
      (∀ v, assigned t v → f v ∈ L v) ∧
      (∀ v w, assigned t v → assigned t w → G.Adj v w → f v ≠ f w) ∧
      (∀ v ∈ I, f v = r v) := by
    induction t with
    | zero =>
      refine ⟨r, ?_, ?_, fun _ _ => rfl⟩
      · intro v hv
        exact (hgood v (hv.resolve_right (Nat.not_lt_zero _))).1
      · intro v w hv hw hadj
        exact (hindep v (hv.resolve_right (Nat.not_lt_zero _))
          w (hw.resolve_right (Nat.not_lt_zero _)) hadj).elim
    | succ t ih =>
      obtain ⟨f, hf, hproper, hpre⟩ := ih (by omega)
      let v : Fin n := ⟨t, by omega⟩
      have hsplit (u : Fin n) (hu : assigned (t + 1) u) : u = v ∨ assigned t u := by
        change u ∈ I ∨ u.val < t + 1 at hu
        rcases hu with huI | hu
        · exact Or.inr (Or.inl huI)
        · by_cases h : u.val = t
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inr (by omega))
      by_cases hvI : v ∈ I
      · have hold (u : Fin n) (hu : assigned (t + 1) u) : assigned t u :=
          (hsplit u hu).elim (fun h => Or.inl (h.symm ▸ hvI)) id
        exact ⟨f, fun u hu => hf u (hold u hu),
          fun u w hu hw => hproper u w (hold u hu) (hold w hw), hpre⟩
      · have hold (u : Fin n) (hu : assigned t u) : u ≠ v := by
          rintro rfl
          exact hu.elim hvI (Nat.lt_irrefl t)
        obtain ⟨c, hc, havoid⟩ :=
          availableColor d G L r f I hdegree hsize (fun u hu => (hgood u hu).2) hpre v
        have avoidsOld (u : Fin n) (hu : assigned t u) (hvu : G.Adj v u) :
            c ≠ f u := havoid u hvu (hu.elim Or.inr Or.inl)
        refine ⟨Function.update f v c, ?_, ?_, ?_⟩
        · intro u hu
          rcases hsplit u hu with rfl | hu
          · simpa using hc
          · simpa [Function.update_of_ne (hold u hu)] using hf u hu
        · intro u w hu hw hadj
          rcases hsplit u hu with rfl | hu <;> rcases hsplit w hw with rfl | hw
          · exact (G.ne_of_adj hadj rfl).elim
          · simpa [Function.update_of_ne (hold w hw)] using avoidsOld w hw hadj
          · simpa [Function.update_of_ne (hold u hu)] using (avoidsOld u hu hadj.symm).symm
          · simpa [Function.update_of_ne (hold u hu), Function.update_of_ne (hold w hw)] using
              hproper u w hu hw hadj
        · intro u hu
          simpa [Function.update_of_ne (hold u (Or.inl hu))] using hpre u hu
  obtain ⟨f, hf, hproper, hpre⟩ := build n le_rfl
  exact ⟨f, fun v => hf v (Or.inr v.isLt),
    fun v w => hproper v w (Or.inr v.isLt) (Or.inr w.isLt), hpre⟩