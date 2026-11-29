import OMAStatements.S_arxiv_2611_27343
import Mathlib

open OMA.S_arxiv_2611_27343

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27343.main := by
  intro X move f r hw hr hf
  funext x
  induction x using hw.induction with
  | h x ih =>
    have hv : ∀ v, v ∈ values move r x ↔ v ∈ values move f x := by
      intro v
      constructor <;> rintro ⟨y, hy, he⟩
      · exact ⟨y, hy, (ih y hy).trans he⟩
      · exact ⟨y, hy, (ih y hy).symm.trans he⟩
    by_cases ht : ∃ y, move x y
    · rcases Nat.even_or_odd (f x) with he | ho
      · obtain ⟨hupper, y, hy, hyval⟩ := (hf x).2 ht |>.1 he
        have hyodd := (hupper y hy).1
        have hpos : 0 < f x := by
          have hodd := Nat.odd_iff.mp hyodd
          omega
        have hne : ¬ (evenValues move r x).Nonempty := by
          rintro ⟨v, hmem, hEven⟩
          obtain ⟨z, hz, rfl⟩ := (hv v).mp hmem
          have h1 := Nat.odd_iff.mp (hupper z hz).1
          have h0 := Nat.even_iff.mp hEven
          omega
        have hval : f y ∈ values move r x := (hv _).mpr ⟨y, hy, rfl⟩
        obtain ⟨v, hgreat, hrv⟩ := (hr x).1 ⟨_, hval⟩ hne
        obtain ⟨z, hz, hzv⟩ := (hv v).mp hgreat.1
        have hlo := hgreat.2 hval
        have hhi := (hupper z hz).2
        omega
      · obtain ⟨⟨y, hy, hyval⟩, hlower⟩ := (hf x).2 ht |>.2 ho
        have hodd := Nat.odd_iff.mp ho
        have hyEven : Even (f y) := Nat.even_iff.mpr (by omega)
        have hval : f y ∈ evenValues move r x := ⟨(hv _).mpr ⟨y, hy, rfl⟩, hyEven⟩
        obtain ⟨v, hleast, hrv⟩ := (hr x).2.1 ⟨_, hval⟩
        have hmem : v ∈ values move r x := hleast.1.1
        obtain ⟨z, hz, hzv⟩ := (hv v).mp hmem
        have hzEven : Even (f z) := hzv ▸ hleast.1.2
        have hlo := hlower z hz hzEven
        have hhi := hleast.2 hval
        omega
    · have hz : f x = 0 := (hf x).1 (fun y hy => ht ⟨y, hy⟩)
      rw [hz, (hr x).2.2]
      rintro ⟨v, y, hy, _⟩
      exact ht ⟨y, hy⟩