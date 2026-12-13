import OMAStatements.S_oeis_a380671

-- Specialize the merged proof's parity barrier to lcm(1,...,100).
-- Its suffix 800 leaves the thousands digit unchanged across the whole window.
namespace DigitBarrier
open OMA.S_oeis_a380671

private abbrev N : ℕ := 69720375229712477164533808935312303556800

private lemma divides (d : ℕ) (lo : 0 < d) (hi : d ≤ 100) : d ∣ N := by
  have h : ∀ i : Fin 100, i.val+1 ∣ N := by decide +kernel
  simpa only [Nat.sub_add_cancel lo] using h ⟨d-1, by omega⟩

private lemma upper (i m : ℕ) (hi : 0 < i) (e : eligible i m)
    (fresh : ∀ j < i, a j ≠ m) : a i ≤ m := by
  cases i with
  | zero => omega
  | succ k =>
    apply Nat.sInf_le
    refine ⟨e, ?_⟩
    clear e hi
    induction k with
    | zero => simp [used]
    | succ k ih =>
      rw [used, List.mem_cons]
      exact fun h => h.elim (fun h => fresh (k+1) (by omega) h.symm)
        (ih (fun j hj => fresh j (by omega)))

private lemma valid (inj : Function.Injective a) (i : ℕ) (hi : 0 < i) : eligible i (a i) := by
  cases i with
  | zero => omega
  | succ k =>
    let s := {m | eligible (k+1) m ∧ m ∉ used k}
    have ne : s.Nonempty := by
      by_contra h
      have eq : a (k+1) = a 0 := by
        change sInf s = 0
        rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
      exact Nat.succ_ne_zero k (inj eq)
    exact (Nat.sInf_mem ne).1

private lemma initial (inj : Function.Injective a) : a 1 = 1 ∧ a 3 = 13 := by
  have v := valid inj
  have h1 : a 1 = 1 := by
    have u := upper 1 1 (by decide) (by unfold eligible share; decide) (by
      intro j hj
      rw [show j = 0 by omega, a]
      decide)
    have := (v 1 (by decide)).1
    omega
  have h2 : a 2 ≠ 13 := by
    have h := v 2 (by decide)
    intro e
    rw [e] at h
    exact (by unfold eligible share; decide : ¬ eligible 2 13) h
  have u := upper 3 13 (by decide) (by unfold eligible share; decide) (by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [a]; decide
    · omega
    · exact h2)
  have no : ∀ y < 13, ¬ eligible 3 y := by unfold eligible share; decide +kernel
  exact ⟨h1, by by_contra ne; exact no _ (by omega : a 3 < 13) (v _ (by decide))⟩

private lemma neighbor {m : ℕ} (cop : N.Coprime m) (b : Nat.dist N m < 100) :
    m+1 = N ∨ m = N+1 := by
  unfold Nat.dist at b
  have one {d : ℕ} (hd : d ∣ N) (hm : d ∣ m) : d = 1 :=
    Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd hd hm)
  rcases lt_trichotomy m N with h|rfl|h
  · have d := divides (N-m) (by omega) (by omega)
    have e := Nat.dvd_sub d (dvd_refl _)
    rw [show N-(N-m) = m by omega] at e
    have := one d e
    omega
  · exact (show N ≠ 1 by decide) ((Nat.coprime_self N).mp cop) |>.elim
  · have d := divides (m-N) (by omega) (by omega)
    have e := Nat.dvd_add d (dvd_refl _)
    rw [show N+(m-N) = m by omega] at e
    have := one d e
    omega

private lemma before (inj : Function.Injective a) (bd : ∀ i, 0 < i → Nat.dist i (a i) < 100)
    (i : ℕ) (hi : 0 < i) (lt : i < N) (even : 2 ∣ i) : a i < N+1 := by
  have hn : N = 69720375229712477164533808935312303556800 := rfl
  have cop := (valid inj N (by decide)).2.1
  have nb := neighbor cop (bd N (by decide))
  have b := bd i hi
  unfold Nat.dist at b
  by_cases far : i+100 ≤ a N
  · omega
  have diff : i < a N := by omega
  have d := divides (a N-i) (by omega) (by omega)
  have gc : i.Coprime (a N) := by
    have e := Nat.dvd_sub (Nat.gcd_dvd_right i (a N)) (Nat.gcd_dvd_left i (a N))
    exact Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd (e.trans d) (Nat.gcd_dvd_right i (a N)))
  have s : share i (a N) := by
    refine ⟨⟨3, by omega⟩, ⟨3, by omega⟩, ?_, ?_, ?_⟩
    · change 1000 ≤ i; omega
    · change 1000 ≤ a N; omega
    · change i/1000%10 = a N/1000%10
      omega
  have fresh (j : ℕ) (hj : j < N) : a j ≠ a N := fun eq => (Nat.ne_of_lt hj) (inj eq)
  have := upper i (a N) hi ⟨by omega,gc,s⟩ (fun j hj => fresh j (by omega))
  have := fresh i lt
  omega

end DigitBarrier

open DigitBarrier OMA.S_oeis_a380671 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380671.main) := by
  rintro ⟨⟨inj,_⟩,bd⟩
  let row (k : ℕ) := if k < 2 then 2*k+1 else 2*k-2
  have large : 13 < N := by decide
  have even : 2 ∣ N := by decide
  have images (k : ℕ) (hk : k ≤ N/2) : a (row k)%2 = 1 ∧ a (row k) < N+1 := by
    obtain ⟨h1,h3⟩ := initial inj
    rcases (show k=0 ∨ k=1 ∨ 2 ≤ k by omega) with rfl | rfl | h
    · change a 1%2 = 1 ∧ a 1 < N+1; omega
    · change a 3%2 = 1 ∧ a 3 < N+1; omega
    rw [show row k = 2*k-2 by simp [row,show ¬ k < 2 by omega]]
    have d : 2 ∣ 2*k-2 := by omega
    refine ⟨?_, before inj bd _ (by omega) (by omega) d⟩
    by_contra ne
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) d (by omega)
      (valid inj (2*k-2) (by omega)).2.1
  let f : Fin (N/2+1) → Fin (N/2) := fun k =>
    ⟨a (row k)/2, by have := images k (by omega); omega⟩
  have fi : Function.Injective f := by
    intro k j eq
    have hk := images k (by omega)
    have hj := images j (by omega)
    have e : a (row k)/2 = a (row j)/2 := congrArg Fin.val eq
    have t := inj (show a (row k) = a (row j) by omega)
    apply Fin.ext
    unfold row at t
    split at t <;> split at t <;> omega
  have bad := Fintype.card_le_of_injective f fi
  rw [Fintype.card_fin,Fintype.card_fin] at bad
  omega
