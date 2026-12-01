import OMAStatements.S_mo_212890

open OMA.S_mo_212890

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext ⟨x,y⟩
  simp only [triangle, p0, p1, p2, Set.mem_setOf_eq, Set.mem_union,
    Set.mem_Icc, Prod.mk.injEq, Prod.fst, Prod.snd]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    by_cases hxhalf : x ≤ 1/2
    · by_cases hyhalf : y ≤ 1/2
      · left; left
        refine ⟨2*x, ⟨by linarith, by linarith⟩, 2*y, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> ring
      · right
        refine ⟨2*x, ⟨by linarith, by linarith⟩, 2*(1-x-y), ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> ring
    · left; right
      refine ⟨2*(1-x-y), ⟨by linarith, by linarith⟩, 2*y, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> ring
  · rintro ((⟨s, ⟨hs0,hs1⟩, t, ⟨ht0,ht1⟩, rfl, rfl⟩ | ⟨s, ⟨hs0,hs1⟩, t, ⟨ht0,ht1⟩, rfl, rfl⟩) | ⟨s, ⟨hs0,hs1⟩, t, ⟨ht0,ht1⟩, rfl, rfl⟩) <;> constructor <;> try constructor <;> linarith
    all_goals linarith