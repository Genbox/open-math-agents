import OMAStatements.S_arxiv_2611_20370
open OMA.S_arxiv_2611_20370

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_20370.main := by
  intro R _ e f g he hf hg
  have trans {a b c : R} (h₁ : subeqv a b) (h₂ : subeqv b c) : subeqv a c := by
    rcases h₁ with ⟨x, y, ⟨hax,hxb⟩, ⟨hby,hya⟩, hxy⟩
    rcases h₂ with ⟨u, v, ⟨hbu,huc⟩, ⟨hcv,hvb⟩, huv⟩
    refine ⟨x*u, v*y, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← mul_assoc, hax]
    · rw [mul_assoc, huc]
    · rw [← mul_assoc, hcv]
    · rw [mul_assoc, hya]
    · calc
        (x*u)*(v*y) = x*(u*v)*y := by simp [mul_assoc]
        _ = x*b*y := by rw [huv]
        _ = a := by rw [hxb, hxy]
  constructor
  · intro h₁ h₂
    apply trans h₁
    rcases h₂ with ⟨x,y,hx,hy,hxy,hyx⟩
    exact ⟨x,y,hx,hy,hxy⟩
  · intro h₁ h₂
    apply trans _ h₂
    rcases h₁ with ⟨x,y,hx,hy,hxy,hyx⟩
    exact ⟨x,y,hx,hy,hxy⟩