import OMAStatements.S_mse_698138

open OMA.S_mse_698138

private theorem composite {u v n : ℤ} (hu : 1 < u) (hv : 1 < v) (h : u*v = n) :
    ¬ Prime n := by
  rintro hp
  have hunit := hp.irreducible.isUnit_or_isUnit h.symm
  rcases hunit with hunit | hunit <;> rw [Int.isUnit_iff] at hunit <;> omega

private theorem factors {n : ℤ} (hn : 2 ≤ n) (hp : ¬ Prime n) :
    ∃ u v : ℤ, 1 < u ∧ 1 < v ∧ u*v = n := by
  let N := n.toNat
  have hN : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hN2 : 2 ≤ N := by omega
  have hpN : ¬ N.Prime := fun h => hp (hN ▸ Nat.prime_iff_prime_int.mp h)
  obtain ⟨u, v, hu, hv, h⟩ := (Nat.not_prime_iff_exists_mul_eq hN2).1 hpN
  have hu1 : 1 < u := by
    by_contra hle
    have hcases : u = 0 ∨ u = 1 := by omega
    rcases hcases with rfl | rfl <;> simp at h <;> omega
  have hv1 : 1 < v := by
    by_contra hle
    have hcases : v = 0 ∨ v = 1 := by omega
    rcases hcases with rfl | rfl <;> simp at h <;> omega
  refine ⟨u, v, by exact_mod_cast hu1, by exact_mod_cast hv1, ?_⟩
  rw [← hN, ← Nat.cast_mul, h]

private theorem residueForms {u v : ℤ} (hu : 1 < u)
    (h : (u*v) % 6 = 1 ∨ (u*v) % 6 = 5) :
    ∃ a : ℤ, 0 < a ∧ (u = 6*a+1 ∨ u = 6*a-1) := by
  have hform : u % 6 = 1 ∨ u % 6 = 5 := by
    rw [Int.mul_emod] at h
    have hu0 : 0 ≤ u % 6 := Int.emod_nonneg _ (by decide)
    have hv0 : 0 ≤ v % 6 := Int.emod_nonneg _ (by decide)
    have hu6 : u % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
    have hv6 : v % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
    interval_cases (u % 6) <;> (first | decide | (interval_cases (v % 6) <;> omega))
  rcases hform with h1 | h5
  · exact ⟨u/6, by omega, Or.inl (by omega)⟩
  · exact ⟨u/6+1, by omega, Or.inr (by omega)⟩

private theorem excluded_of_factor {k r u v : ℤ} (hr : r = -1 ∨ r = 1)
    (hu : 1 < u) (hv : 1 < v) (h : u*v = 6*k+r) : excluded k := by
  have hm : (u*v) % 6 = 1 ∨ (u*v) % 6 = 5 := by omega
  obtain ⟨a, ha, ha'⟩ := residueForms hu hm
  rw [mul_comm] at hm
  obtain ⟨b, hb, hb'⟩ := residueForms hv hm
  refine ⟨a,b,ha,hb,?_⟩
  rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> rw [h1,h2] at h
  · have e : (6*a+1)*(6*b+1) = 6*(6*a*b+a+b)+1 := by ring
    rw [e] at h
    exact Or.inl (by omega)
  · have e : (6*a+1)*(6*b-1) = 6*(6*a*b-a+b)-1 := by ring
    rw [e] at h
    exact Or.inr (Or.inr (Or.inr (by omega)))
  · have e : (6*a-1)*(6*b+1) = 6*(6*a*b+a-b)-1 := by ring
    rw [e] at h
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · have e : (6*a-1)*(6*b-1) = 6*(6*a*b-a-b)+1 := by ring
    rw [e] at h
    exact Or.inr (Or.inl (by omega))

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨hm,hp⟩ ⟨a,b,ha,hb,h | h | h | h⟩
    · exact composite (u := 6*a+1) (v := 6*b+1) (by omega) (by omega) (by rw [h]; ring) hp
    · exact composite (u := 6*a-1) (v := 6*b-1) (by omega) (by omega) (by rw [h]; ring) hp
    · exact composite (u := 6*a-1) (v := 6*b+1) (by omega) (by omega) (by rw [h]; ring) hm
    · exact composite (u := 6*a+1) (v := 6*b-1) (by omega) (by omega) (by rw [h]; ring) hm
  · intro he
    constructor
    · by_contra hp
      obtain ⟨u,v,hu,hv,h⟩ := factors (by omega) hp
      exact he (excluded_of_factor (r := -1) (Or.inl rfl) hu hv (by omega))
    · by_contra hp
      obtain ⟨u,v,hu,hv,h⟩ := factors (by omega) hp
      exact he (excluded_of_factor (r := 1) (Or.inr rfl) hu hv h)