import OMAStatements.S_arxiv_2611_14161
import Mathlib

open OMA.S_arxiv_2611_14161

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14161.main := by
  intro n _
  have hform (x : ℤ × ℤ × ℤ) : squareSum (transform x) = form x := by
    simp only [squareSum, transform, form]
    ring
  let phi : {v : ℤ × ℤ × ℤ // form v = n} →
      {v : ℤ × ℤ × ℤ // squareSum v = n ∧ (5:ℤ) ∣ v.1+v.2.1+2*v.2.2} :=
    fun x => ⟨transform x.val, (hform x.val).trans x.property, ⟨-x.val.2.2, by simp [transform]; ring⟩⟩
  refine ⟨Equiv.ofBijective phi ⟨?_,?_⟩, fun _ => rfl⟩
  · intro a b e
    apply Subtype.ext
    have h := congrArg Subtype.val e
    change transform a.val = transform b.val at h
    rcases a with ⟨⟨x,y,z⟩,ha⟩
    rcases b with ⟨⟨X,Y,Z⟩,hb⟩
    change (x+y, -x+y-z, -y-2*z) = (X+Y, -X+Y-Z, -Y-2*Z) at h
    simp only [Prod.mk.injEq] at h
    change (x,y,z) = (X,Y,Z)
    simp only [Prod.mk.injEq]; omega
  · intro a
    rcases a with ⟨⟨X,Y,Z⟩,hN,⟨q,hq⟩⟩
    let z := -q
    let y := -Z-2*z
    let x := X-y
    have ht : transform (x,y,z) = (X,Y,Z) := by
      simp only [transform, Prod.mk.injEq]
      dsimp [x,y,z] at *
      omega
    refine ⟨⟨(x,y,z), ?_⟩, Subtype.ext ht⟩
    rw [← hform, ht]
    exact hN