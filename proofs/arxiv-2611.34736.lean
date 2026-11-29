import OMAStatements.S_arxiv_2611_34736
import Mathlib

open OMA.S_arxiv_2611_34736

private lemma row_le_entry (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases he : k = n
    · subst k
      have h := Nat.choose_symm (n := n + 1) (k := 1) (Nat.succ_pos n)
      simpa only [Nat.add_sub_cancel, Nat.choose_one_right] using h.ge
    by_cases hone : k = 1
    · simp [hone]
    have hlt : k < n := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [Nat.choose_succ_succ']
    have hfirst := ih (r + 1) (by omega) hlt
    have hsecond := Nat.choose_pos (show r ≤ n by omega)
    omega

private lemma mem_occurrences {a n k : ℕ} :
    (n, k) ∈ occurrences a ↔ 1 ≤ k ∧ k < n ∧ n.choose k = a := by
  rw [occurrences, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  change (n < a + 1 ∧ k < a + 1) ∧ (1 ≤ k ∧ k < n ∧ n.choose k = a) ↔ _
  constructor
  · exact And.right
  · intro h
    have hb := row_le_entry n k h.1 h.2.1
    rw [h.2.2] at hb
    exact ⟨⟨by omega, by omega⟩, h⟩

private lemma mem_left {a n k : ℕ} :
    (n, k) ∈ leftInterior a ↔
      (1 ≤ k ∧ k < n ∧ n.choose k = a) ∧ (2 ≤ k ∧ 2 * k ≤ n) := by
  rw [leftInterior, Finset.mem_filter, mem_occurrences]

private lemma symm_mem {a n k : ℕ} (h : (n, k) ∈ occurrences a) :
    (n, n - k) ∈ occurrences a := by
  obtain ⟨hk, hkn, hc⟩ := mem_occurrences.mp h
  exact mem_occurrences.mpr ⟨by omega, by omega,
    (Nat.choose_symm (by omega : k ≤ n)).trans hc⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34736.main := by
  intro a ha
  let L := leftInterior a
  let S := L.filter (fun p => 2 * p.2 < p.1)
  let C := L.filter (fun p => ¬ 2 * p.2 < p.1)
  let E : Finset (ℕ × ℕ) := {(a, 1), (a, a - 1)}
  let T := S.image reflect
  have hr {p : ℕ × ℕ} (h : p ∈ S) :
      (1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.choose p.2 = a) ∧
        (2 ≤ p.2 ∧ 2 * p.2 < p.1) := by
    obtain ⟨hL, hs⟩ := Finset.mem_filter.mp h
    obtain ⟨hO, h₂, _⟩ := mem_left.mp (show (p.1,p.2) ∈ L from hL)
    exact ⟨hO, h₂, hs⟩
  have hright {p : ℕ × ℕ} (h : p ∈ T) :
      p ∈ occurrences a ∧ 2 ≤ p.1 - p.2 ∧ p.1 < 2 * p.2 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hO, h₂, hs⟩ := hr hq
    change (q.1, q.1 - q.2) ∈ occurrences a ∧
      2 ≤ q.1 - (q.1 - q.2) ∧ q.1 < 2 * (q.1 - q.2)
    exact ⟨symm_mem (mem_occurrences.mpr hO), by omega, by omega⟩
  have hLT : Disjoint L T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    have hl := (mem_left.mp (show (p.1,p.2) ∈ L from hp)).2.2
    have hh := (hright ht).2.2
    omega
  have hE : Disjoint E (L ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro p he hp
    rcases Finset.mem_union.mp hp with hL | hT
    · obtain ⟨hO, h₂, hbound⟩ := mem_left.mp (show (p.1,p.2) ∈ L from hL)
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp at h₂ hbound <;> omega
    · obtain ⟨hO, h₂, hbound⟩ := hright hT
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp at h₂ hbound <;> omega
  have hsplit : occurrences a = E ∪ (L ∪ T) := by
    ext p
    rcases p with ⟨n,k⟩
    simp only [Finset.mem_union]
    constructor
    · intro hp
      obtain ⟨hk, hkn, hc⟩ := mem_occurrences.mp hp
      by_cases h1 : k = 1
      · subst k
        simp at hc
        subst n
        exact Or.inl (by simp [E])
      by_cases hlast : n - k = 1
      · have hn : n = a := by
          simpa [hlast] using (Nat.choose_symm (by omega : k ≤ n)).trans hc
        subst n
        exact Or.inl (by simp [E, show k = a - 1 by omega])
      by_cases hhalf : 2 * k ≤ n
      · exact Or.inr (Or.inl (mem_left.mpr ⟨⟨hk, hkn, hc⟩, by omega, hhalf⟩))
      · refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨(n,n-k), ?_, ?_⟩))
        · exact Finset.mem_filter.mpr ⟨mem_left.mpr
            ⟨mem_occurrences.mp (symm_mem hp), by omega, by omega⟩, by omega⟩
        · simp [reflect, show n - (n - k) = k by omega]
    · rintro (he | hl | ht)
      · simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he | he
        · cases he
          exact mem_occurrences.mpr ⟨by omega, by omega, Nat.choose_one_right _⟩
        · cases he
          exact symm_mem (mem_occurrences.mpr ⟨by omega, by omega, Nat.choose_one_right _⟩ :
            (a, 1) ∈ occurrences a)
      · exact mem_occurrences.mpr (mem_left.mp hl).1
      · exact (hright ht).1
  have hEcard : E.card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [show 1 ≠ a - 1 by omega]
  have hTcard : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv h
    have hu' := (hr hu).1.2.1
    have hv' := (hr hv).1.2.1
    have hpair : (u.1, u.1 - u.2) = (v.1, v.1 - v.2) := h
    injection hpair with hfirst hsnd
    exact Prod.ext hfirst (by omega)
  have hLC : L.card = S.card + C.card := by
    exact (Finset.card_filter_add_card_filter_not (s := L) (fun p => 2 * p.2 < p.1)).symm
  have hCcard : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu, hun⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv, hvn⟩ := Finset.mem_filter.mp hv
    obtain ⟨huo, _, hul⟩ := mem_left.mp (show (u.1,u.2) ∈ L from hu)
    obtain ⟨hvo, _, hvl⟩ := mem_left.mp (show (v.1,v.2) ∈ L from hv)
    have hue : u.1 = 2 * u.2 := by omega
    have hve : v.1 = 2 * v.2 := by omega
    have huc := huo.2.2
    have hvc := hvo.2.2
    rw [hue, ← Nat.centralBinom_eq_two_mul_choose] at huc
    rw [hve, ← Nat.centralBinom_eq_two_mul_choose] at hvc
    have he := Nat.centralBinom_strictMono.injective (huc.trans hvc.symm)
    exact Prod.ext (by omega) he
  rw [hsplit, Finset.card_union_of_disjoint hE, Finset.card_union_of_disjoint hLT, hEcard, hTcard]
  change 4 < 2 + (L.card + S.card) ↔ 2 ≤ L.card
  omega