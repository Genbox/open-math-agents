import OMAStatements.S_mo_15229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_15229.main := by
  constructor
  · intro L _ _ I J hIJ
    constructor
    · rintro ⟨f, -, hf⟩ x y
      have h := f.map_lie ((x, 0) : I × J) ((0, y) : I × J)
      have h1 : ⁅((x, 0) : I × J), ((0, y) : I × J)⁆ = 0 := by
        ext <;> simp
      rw [h1, map_zero, hf, hf] at h
      simpa using h.symm
    · intro hc
      let g : (I × J) →ₗ[ℚ] L := (I.incl.toLinearMap ∘ₗ LinearMap.fst ℚ I J) +
        (J.incl.toLinearMap ∘ₗ LinearMap.snd ℚ I J)
      have hg : ∀ p : I × J, g p = (p.1 : L) + (p.2 : L) := fun p => rfl
      refine ⟨{ toLinearMap := g, map_lie' := ?_ }, ?_, fun p => hg p⟩
      · intro p q
        show g ⁅p, q⁆ = ⁅g p, g q⁆
        have e1 : ⁅p, q⁆ = (⁅p.1, q.1⁆, ⁅p.2, q.2⁆) := rfl
        rw [e1, hg, hg, hg]
        have c1 := hc p.1 q.2
        have c2 := hc q.1 p.2
        have c3 : ⁅(q.1 : L), (p.2 : L)⁆ = -⁅(p.2 : L), (q.1 : L)⁆ := lie_skew _ _ |>.symm
        simp only [LieSubmodule.coe_bracket, lie_add, add_lie]
        rw [c1]
        have : ⁅(p.2 : L), (q.1 : L)⁆ = 0 := by
          rw [← lie_skew (p.2 : L) (q.1 : L), c2, neg_zero]
        rw [this]; simp
      · intro l
        have hl : l ∈ I ⊔ J := by rw [hIJ]; trivial
        obtain ⟨y, hy, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hl
        exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
  · intro G _ H K _ _ hHK
    constructor
    · rintro ⟨i, f, -, -, -, -, hf⟩ h k
      have h1 : f (h, k) = f (h, 1) * f (1, k) := by
        rw [← map_mul]; congr 1; ext <;> simp
      have h2 : f (h, k) = f (1, k) * f (h, 1) := by
        rw [← map_mul]; congr 1; ext <;> simp
      rw [h1, hf, hf] at h2
      have h3 := h2; simp at h3; exact h3
    · intro hc
      let f : (H × K) →* G :=
        { toFun := fun p => (p.1 : G) * (p.2 : G)
          map_one' := by simp
          map_mul' := by
            intro p q
            simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
            have := (hc q.1 p.2).eq
            calc (p.1 : G) * q.1 * ((p.2 : G) * q.2) = p.1 * (q.1 * p.2) * q.2 := by group
              _ = p.1 * (p.2 * q.1) * q.2 := by rw [this]
              _ = _ := by group }
      let i : (H ⊓ K : Subgroup G) →* H × K :=
        { toFun := fun a => (⟨a, a.2.1⟩, ⟨(a : G)⁻¹, K.inv_mem a.2.2⟩)
          map_one' := by ext <;> simp
          map_mul' := by
            intro a b
            ext
            · simp
            · have this : (b : G) * a = a * b := (hc ⟨b, b.2.1⟩ ⟨a, a.2.2⟩).eq
              show ((a * b : (H ⊓ K : Subgroup G)) : G)⁻¹ = (a : G)⁻¹ * (b : G)⁻¹
              simp only [Subgroup.coe_mul, mul_inv_rev]
              rw [← mul_inv_rev, ← mul_inv_rev, this] }
      refine ⟨i, f, ?_, ?_, ?_, ?_, fun p => rfl⟩
      · intro a b hab
        have := congrArg (fun p : H × K => (p.1 : G)) hab
        exact Subtype.ext this
      · intro g
        have hg : g ∈ H ⊔ K := by rw [hHK]; trivial
        have hg' : g ∈ ((H ⊔ K : Subgroup G) : Set G) := hg
        rw [Subgroup.normal_mul] at hg'
        obtain ⟨h, hh, k, hk, rfl⟩ := hg'
        exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
      · ext ⟨h, k⟩
        constructor
        · rintro ⟨a, ha⟩
          rw [MonoidHom.mem_ker, ← ha]
          show (a : G) * (a : G)⁻¹ = 1
          simp
        · intro hk
          rw [MonoidHom.mem_ker] at hk
          have hk' : (h : G) * (k : G) = 1 := hk
          have hkh : (k : G) = (h : G)⁻¹ := by
            exact eq_inv_of_mul_eq_one_right hk'
          have hmem : (h : G) ∈ H ⊓ K := ⟨h.2, by
            have : (h : G) = (k : G)⁻¹ := eq_inv_of_mul_eq_one_left hk'
            rw [this]; exact K.inv_mem k.2⟩
          refine ⟨⟨h, hmem⟩, ?_⟩
          ext
          · rfl
          · show (h : G)⁻¹ = k
            exact hkh.symm
      · intro a
        exact ⟨rfl, rfl⟩
