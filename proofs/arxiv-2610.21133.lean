import OMAStatements.S_arxiv_2610_21133
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_21133.main := by
  intro V inst G o f ho hlip hdown
  classical
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image univ f ⟨o, mem_univ _⟩
  have hzo : z = o := by
    by_contra h
    obtain ⟨y, hay, hfy⟩ := hdown z h
    have := hmin y (mem_univ y)
    omega
  have hnonneg : ∀ x, 0 ≤ f x := by
    intro x
    have h := hmin x (mem_univ x)
    simpa [hzo, ho] using h
  have hzero : ∀ x, f x = 0 → x = o := by
    intro x hx
    by_contra h
    obtain ⟨y, hay, hfy⟩ := hdown x h
    have := hnonneg y
    omega
  have hw : ∀ x, ∃ p : G.Walk o x, (p.length : ℤ) = f x := by
    intro x
    have haux : ∀ m : ℕ, ∀ x, f x = (m : ℤ) → ∃ p : G.Walk o x, (p.length : ℤ) = f x := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro x hfx
        by_cases hm : m = 0
        · subst m
          have hxo : x = o := hzero x (by simpa using hfx)
          subst x
          exact ⟨.nil, by simp [ho]⟩
        · have hxo : x ≠ o := by intro h; subst x; simp [ho] at hfx; omega
          obtain ⟨y, hay, hfy⟩ := hdown x hxo
          have hmpos : 0 < m := by omega
          have hy : f y = ((m - 1 : ℕ) : ℤ) := by omega
          obtain ⟨p, hp⟩ := ih (m - 1) (by omega) y hy
          refine ⟨p.concat hay.symm, ?_⟩
          simp only [SimpleGraph.Walk.length_concat, Nat.cast_add, Nat.cast_one]
          omega
    exact haux (f x).toNat x (Int.toNat_of_nonneg (hnonneg x)).symm
  have hreach : ∀ x, G.Reachable o x := by
    intro x
    obtain ⟨p, hp⟩ := hw x
    exact ⟨p⟩
  have hconn : G.Connected := by
    letI : Nonempty V := ⟨o⟩
    apply SimpleGraph.Connected.mk
    intro x y
    exact (hreach x).symm.trans (hreach y)
  have hlower : ∀ u v (p : G.Walk u v), f v ≤ f u + p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u v w huv p ih =>
      have hb := hlip u v huv
      have : f v ≤ f u + 1 := by have := (abs_le.mp hb).1; omega
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  refine ⟨hconn, ?_⟩
  intro x
  obtain ⟨p, hp⟩ := hw x
  have hu : (G.dist o x : ℤ) ≤ f x := by
    have hd : (G.dist o x : ℤ) ≤ (p.length : ℤ) := by exact_mod_cast G.dist_le p
    omega
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist o x
  have hl := hlower o x q
  rw [ho, hq] at hl
  omega