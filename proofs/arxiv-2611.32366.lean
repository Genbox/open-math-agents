import OMAStatements.S_arxiv_2611_32366

open OMA.S_arxiv_2611_32366

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32366.main := by
  intro G _ p
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hp
    have hmul (x y : G) : p (x * y) = p x * (p 1)⁻¹ * p y := by
      obtain ⟨k, hk⟩ := (hp (leftTranslation G x)).mp ⟨x, rfl⟩
      have hall (z : G) : k * p z = p (x * z) := by
        have h := congrArg (fun q : Equiv.Perm G => q (p z)) hk
        change k * p z = p (x * p.symm (p z)) at h
        rwa [p.symm_apply_apply] at h
      have hone : k = p x * (p 1)⁻¹ := by
        have hx := hall 1
        rw [mul_one] at hx
        rw [← hx, mul_assoc, mul_inv_cancel, mul_one]
      rw [← hall y, hone]
    let θ : G ≃* G :=
      { toEquiv := p.trans (Equiv.mulLeft (p 1)⁻¹)
        map_mul' := by
          intro x y
          change (p 1)⁻¹ * p (x * y) = ((p 1)⁻¹ * p x) * ((p 1)⁻¹ * p y)
          rw [hmul]
          simp [mul_assoc] }
    refine ⟨p 1, θ, fun x => ?_⟩
    change p x = p 1 * ((p 1)⁻¹ * p x)
    simp
  · rintro ⟨g, θ, hp⟩ t
    have hc (x : G) :
        p * leftTranslation G x * p⁻¹ = leftTranslation G (g * θ x * g⁻¹) := by
      ext z
      obtain ⟨y, rfl⟩ := p.surjective z
      change p (x * p.symm (p y)) = (g * θ x * g⁻¹) * p y
      rw [p.symm_apply_apply, hp (x * y), hp y, map_mul]
      simp [mul_assoc]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨g * θ x * g⁻¹, (hc x).symm⟩
    · rintro ⟨k, hk⟩
      let x := θ.symm (g⁻¹ * k * g)
      have hx : g * θ x * g⁻¹ = k := by
        simp [x, mul_assoc]
      have e : p * leftTranslation G x * p⁻¹ = p * t * p⁻¹ := by
        rw [hc, hx, hk]
      exact ⟨x, mul_left_cancel (mul_right_cancel e)⟩