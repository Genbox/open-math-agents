import OMAStatements.S_arxiv_2611_28415
import Mathlib

open OMA.S_arxiv_2611_28415

private lemma count_assignments {V : Type} [Fintype V] [DecidableEq V]
    (u v : V) (huv : u ≠ v) :
    4 * ((Finset.univ : Finset (V → Bool)).filter
      (fun f => f u = false ∧ f v = true)).card = Fintype.card (V → Bool) := by
  let Good := {f : V → Bool // f u = false ∧ f v = true}
  let equiv : (V → Bool) ≃ Good × Bool × Bool := {
    toFun := fun f =>
      (⟨fun i => if i = u then false else if i = v then true else f i,
        by simp [huv.symm]⟩, f u, f v)
    invFun := fun h i => if i = u then h.2.1 else if i = v then h.2.2 else h.1.val i
    left_inv := by
      intro f
      funext i
      by_cases hi : i = u <;> by_cases hj : i = v <;> simp [hi, hj, huv.symm]
    right_inv := by
      rintro ⟨⟨f, hfu, hfv⟩, x, y⟩
      refine Prod.ext (Subtype.ext ?_) ?_
      · funext i
        by_cases hi : i = u <;> by_cases hj : i = v <;> simp [hi, hj, huv.symm, hfu, hfv]
      · simp [huv.symm] }
  have hc := Fintype.card_congr equiv
  have hG : Fintype.card Good =
      ((Finset.univ : Finset (V → Bool)).filter (fun f => f u = false ∧ f v = true)).card := by
    exact Fintype.card_of_subtype _ (by simp)
  simpa [Fintype.card_prod, hG, mul_comm] using hc.symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28415.main := by
  intro V _ _ E
  let M := nonloops E
  let good (f : V → Bool) (e : V × V) : Prop := f e.1 = false ∧ f e.2 = true
  let cross (f : V → Bool) : ℕ := (M.filter (good f)).card
  have hsum : (∑ f : V → Bool, 4 * cross f) = Fintype.card (V → Bool) * M.card := by
    simp only [cross, Finset.card_filter]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ e ∈ M, ∑ f : V → Bool, 4 * (if good f e then 1 else 0)) =
          ∑ _e ∈ M, Fintype.card (V → Bool) := by
        apply Finset.sum_congr rfl
        intro e he
        have hne : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2
        rw [← Finset.mul_sum, ← Finset.card_filter]
        exact count_assignments e.1 e.2 hne
      _ = Fintype.card (V → Bool) * M.card := by simp [mul_comm]
  have hev : ∃ f : V → Bool, M.card ≤ 4 * cross f := by
    by_contra! h
    have hlt : (∑ f : V → Bool, 4 * cross f) < ∑ _f : V → Bool, M.card :=
      Finset.sum_lt_sum_of_nonempty ⟨fun _ => false, Finset.mem_univ _⟩ (fun f _ => h f)
    rw [hsum] at hlt
    simp at hlt
  obtain ⟨f, hf⟩ := hev
  let X := Finset.univ.filter (fun i => f i = false)
  let Y := Finset.univ.filter (fun i => f i = true)
  refine ⟨X, Y, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    have he : false = true := ((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2
    exact Bool.noConfusion he
  · have he : M.filter (good f) = crossing E X Y := by
      ext e
      simp only [M, good, crossing, nonloops, X, Y, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨he, _⟩, h⟩
        exact ⟨he, h⟩
      · rintro ⟨he, h₁, h₂⟩
        refine ⟨⟨he, ?_⟩, h₁, h₂⟩
        intro heq
        rw [heq, h₂] at h₁
        exact Bool.noConfusion h₁
    change M.card ≤ 4 * (M.filter (good f)).card at hf
    rwa [← he]