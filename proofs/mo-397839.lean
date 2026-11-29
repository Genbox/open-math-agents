import OMAStatements.S_mo_397839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397839.main := by
  intro X f m hs h1 h2
  have T0 : ∀ c : Fin 3, c ≠ 1 → c ≠ 2 → c = 0 := by decide
  have T1 : ∀ c : Fin 3, c ≠ 0 → c ≠ 2 → c = 1 := by decide
  have T2 : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
  obtain ⟨x0, hx0⟩ := hs 0
  obtain ⟨x1, hx1⟩ := hs 1
  obtain ⟨x2, hx2⟩ := hs 2
  have hd01 : f x0 ≠ f x1 := by rw [hx0, hx1]; decide
  have hd02 : f x0 ≠ f x2 := by rw [hx0, hx2]; decide
  have hd12 : f x1 ≠ f x2 := by rw [hx1, hx2]; decide
  -- f (x0 * x1) = 2
  have a01 : f (m x0 x1) = 2 := by
    have := h1 x0 x1 hd01
    rw [hx0, hx1] at this
    exact T2 _ (fun h => this.1 h.symm) this.2
  have a12 : f (m x1 x2) = 0 := by
    have := h1 x1 x2 hd12
    rw [hx1, hx2] at this
    exact T0 _ (fun h => this.1 h.symm) this.2
  have a01' : f (m x0 x1) ≠ f x1 := (h1 x0 x1 hd01).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H
    have e := H x0 x1 x2
    have l : f (m (m x0 x1) x2) = 2 := by
      have := h2 (m x0 x1) x2 (by rw [a01, hx2])
      rw [← this, a01]
    have r : f (m x0 (m x1 x2)) = 0 := by
      have := h2 x0 (m x1 x2) (by rw [a12, hx0])
      rw [← this, hx0]
    rw [e, r] at l
    exact absurd l (by decide)
  · refine ⟨x0, x1, fun e => ?_⟩
    have yy : f (m x1 x1) = 1 := by rw [← h2 x1 x1 rfl, hx1]
    have l : f (m x0 (m x1 x1)) = 2 := by
      have := h1 x0 (m x1 x1) (by rw [yy, hx0]; decide)
      rw [yy, hx0] at this
      exact T2 _ (fun h => this.1 h.symm) this.2
    have r : f (m (m x0 x1) x1) = 0 := by
      have := h1 (m x0 x1) x1 (by rw [a01, hx1]; decide)
      rw [a01, hx1] at this
      exact T0 _ this.2 (fun h => this.1 h.symm)
    rw [e, r] at l
    exact absurd l (by decide)
  · refine ⟨x0, x1, fun e => ?_⟩
    have yy : f (m x1 x1) = 1 := by rw [← h2 x1 x1 rfl, hx1]
    have b : f (m x1 x0) = 2 := by
      have := h1 x1 x0 hd01.symm
      rw [hx0, hx1] at this
      exact T2 _ this.2 (fun h => this.1 h.symm)
    have l : f (m (m x1 x1) x0) = 2 := by
      have := h1 (m x1 x1) x0 (by rw [yy, hx0]; decide)
      rw [yy, hx0] at this
      exact T2 _ (fun h => this.2 h) (fun h => this.1 h.symm)
    have r : f (m x1 (m x1 x0)) = 0 := by
      have := h1 x1 (m x1 x0) (by rw [b, hx1]; decide)
      rw [b, hx1] at this
      exact T0 _ (fun h => this.1 h.symm) this.2
    rw [e, r] at l
    exact absurd l (by decide)
  · rintro ⟨e, he⟩
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ f e := by
      by_cases h : f x0 = f e
      · exact ⟨x1, fun h' => hd01 (h.trans h'.symm)⟩
      · exact ⟨x0, h⟩
    have := (h1 e y (Ne.symm hy)).2
    rw [he y] at this
    exact this rfl
  · rintro ⟨e, he⟩
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ f e := by
      by_cases h : f x0 = f e
      · exact ⟨x1, fun h' => hd01 (h.trans h'.symm)⟩
      · exact ⟨x0, h⟩
    have := (h1 y e hy).1
    rw [he y] at this
    exact this rfl
  · rintro ⟨a, ha⟩
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ f a := by
      by_cases h : f x0 = f a
      · exact ⟨x1, fun h' => hd01 (h.trans h'.symm)⟩
      · exact ⟨x0, h⟩
    have := (h1 a y (Ne.symm hy)).1
    rw [ha y] at this
    exact this rfl
  · rintro ⟨a, ha⟩
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ f a := by
      by_cases h : f x0 = f a
      · exact ⟨x1, fun h' => hd01 (h.trans h'.symm)⟩
      · exact ⟨x0, h⟩
    have := (h1 y a hy).2
    rw [ha y] at this
    exact this rfl
