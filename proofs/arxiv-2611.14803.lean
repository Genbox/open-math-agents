import OMAStatements.S_arxiv_2611_14803

open OMA.S_arxiv_2611_14803

private theorem forward (n k x y z : ℚ) (hk : 0 < k) (h : triple n x y z) :
    triple (k^2*n) (k*x) (k*y) (k*z) := by
  rcases h with ⟨hx, hxy, hyz, hzn, heq⟩
  have hy : 0 < y := lt_trans hx hxy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  refine ⟨mul_pos hk hx, by nlinarith, by nlinarith, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hk]
  · field_simp at heq ⊢
    nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14803.main := by
  intro n k hk
  have hkq : (0:ℚ) < k := by exact_mod_cast hk
  have hk0 : (k:ℚ) ≠ 0 := ne_of_gt hkq
  constructor
  · constructor
    · intro p hp
      exact forward n k p.1 p.2.1 p.2.2 hkq hp
    · constructor
      · intro a ha b hb hab
        rcases a with ⟨a,b,c⟩
        rcases b with ⟨d,e,f⟩
        simp only [scale, Prod.mk.injEq] at hab
        ext <;> nlinarith [hab.1, hab.2.1, hab.2.2]
      · intro p hp
        refine ⟨scale (1/(k:ℚ)) p, ?_, ?_⟩
        · have h := forward ((k:ℚ)^2 * n) (1/(k:ℚ)) p.1 p.2.1 p.2.2 (by positivity) hp
          change triple n _ _ _
          convert h using 1 <;> (try dsimp [scale]) <;> field_simp <;> ring
        · rcases p with ⟨a,b,c⟩
          simp [scale, hk0]
  · intro p hp
    have hy : p.2.1 ≠ 0 := ne_of_gt (lt_trans hp.1 hp.2.1)
    dsimp [scale]
    field_simp