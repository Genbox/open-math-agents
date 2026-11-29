import OMAStatements.S_arxiv_2611_18250

open OMA.S_arxiv_2611_18250

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18250.main := by
  classical
  intro X a b c d hd
  dsimp only
  have inj : Function.Injective (fun x : ℝ × ℝ => (projection a b x, projection c d x)) := by
    intro x y h
    have h₁ : a*x.1+b*x.2 = a*y.1+b*y.2 := congrArg Prod.fst h
    have h₂ : c*x.1+d*x.2 = c*y.1+d*y.2 := congrArg Prod.snd h
    have hx : (a*d-b*c)*(x.1-y.1) = 0 := by linear_combination d*h₁-b*h₂
    have hy : (a*d-b*c)*(x.2-y.2) = 0 := by linear_combination a*h₂-c*h₁
    apply Prod.ext
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd)
  have hc : X.card ≤ ((X.image (projection a b)).product (X.image (projection c d))).card := by
    apply Finset.card_le_card_of_injOn (fun x => (projection a b x, projection c d x))
    · intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
    · intro x hx y hy hxy
      exact inj hxy
  simp only [Finset.product_eq_sprod, Finset.card_product] at hc
  constructor
  · exact hc
  · rintro ⟨hP,hQ⟩
    nlinarith [sq_nonneg ((X.image (projection a b)).card - (X.image (projection c d)).card)]