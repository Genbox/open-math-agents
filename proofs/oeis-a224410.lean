import OMAStatements.S_oeis_a224410
import Mathlib

namespace OMA.S_oeis_a224410
section kit
variable {S A : Type} [Fintype A]

def RunAcc (ok : S → A → Prop) (nx : S → A → S) : S → List A → Prop
  | _, [] => True
  | s, a :: l => ok s a ∧ RunAcc ok nx (nx s a) l

def V (ok : S → A → Prop) [∀ s a, Decidable (ok s a)] (nx : S → A → S) : ℕ → S → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ a, if ok s a then V ok nx n (nx s a) else 0

instance finLen (A : Type) [Fintype A] (n : ℕ) (P : List A → Prop) :
    Finite {l : List A // l.length = n ∧ P l} := by
  have : Finite {l : List A // l.length = n} := inferInstanceAs (Finite (List.Vector A n))
  exact Finite.of_injective (fun x : {l : List A // l.length = n ∧ P l} =>
    (⟨x.1, x.2.1⟩ : {l : List A // l.length = n})) (fun x y h => by
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h)

theorem cnt (ok : S → A → Prop) [∀ s a, Decidable (ok s a)] (nx : S → A → S) (n : ℕ) (s : S) :
    Nat.card {l : List A // l.length = n ∧ RunAcc ok nx s l} = V ok nx n s := by
  induction n generalizing s with
  | zero =>
    simp only [V]
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨⟨[], rfl, trivial⟩⟩⟩
    apply Subtype.ext
    have h1 := List.length_eq_zero_iff.mp x.2.1
    have h2 := List.length_eq_zero_iff.mp y.2.1
    rw [h1, h2]
  | succ n ih =>
    have e : {l : List A // l.length = n + 1 ∧ RunAcc ok nx s l} ≃
        Σ a : A, {l : List A // l.length = n ∧ (ok s a ∧ RunAcc ok nx (nx s a) l)} :=
      { toFun := fun x => match x with
          | ⟨[], h, _⟩ => absurd h (by simp)
          | ⟨a :: l, h, hacc⟩ => ⟨a, ⟨l, by simpa using h, hacc⟩⟩
        invFun := fun p => ⟨p.1 :: p.2.1, by simp [p.2.2.1], p.2.2.2⟩
        left_inv := by
          rintro ⟨l, h, hacc⟩
          cases l with
          | nil => simp at h
          | cons a l => rfl
        right_inv := by
          rintro ⟨a, l, h⟩
          rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [V]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : ok s a
    · simp only [h, if_true, true_and]
      exact ih _
    · simp only [h, if_false, false_and]
      simp

theorem rec_gen (ok : S → A → Prop) [∀ s a, Decidable (ok s a)] (nx : S → A → S)
    (T : S → Prop) (hT : ∀ s a, T s → ok s a → T (nx s a)) (n0 m : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ s, T s → ∑ j ∈ Finset.range (m + 1), c j * (V ok nx (n0 + j) s : ℤ) = 0) :
    ∀ n s, T s → ∑ j ∈ Finset.range (m + 1), c j * (V ok nx (n0 + n + j) s : ℤ) = 0 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro s hs
    have : ∀ j, (V ok nx (n0 + (n + 1) + j) s : ℤ) =
        ∑ a, if ok s a then (V ok nx (n0 + n + j) (nx s a) : ℤ) else 0 := by
      intro j
      rw [show n0 + (n + 1) + j = (n0 + n + j) + 1 by omega]
      simp [V]
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : ok s a
    · have := ih (nx s a) (hT s a hs h)
      simp only [h, if_true]
      simpa [← Finset.mul_sum] using this
    · simp [h]

theorem rec_next (ok : S → A → Prop) [∀ s a, Decidable (ok s a)] (nx : S → A → S)
    (T : S → Prop) (hT : ∀ s a, T s → ok s a → T (nx s a)) (n0 m : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ s, T s → ∑ j ∈ Finset.range (m + 1), c j * (V ok nx (n0 + j) s : ℤ) = 0)
    (s : S) (hs : ∀ a, ok s a → T (nx s a)) (n : ℕ) :
    ∑ j ∈ Finset.range (m + 1), c j * (V ok nx (n0 + n + 1 + j) s : ℤ) = 0 := by
  have : ∀ j, (V ok nx (n0 + n + 1 + j) s : ℤ) =
      ∑ a, if ok s a then (V ok nx (n0 + n + j) (nx s a) : ℤ) else 0 := by
    intro j
    rw [show n0 + n + 1 + j = (n0 + n + j) + 1 by omega]
    simp [V]
  simp only [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : ok s a
  · have := rec_gen ok nx T hT n0 m c h0 n (nx s a) (hs a h)
    simp only [h, if_true]
    simpa [← Finset.mul_sum] using this
  · simp [h]
end kit


section flags

def KUni (s : List ℕ) : Prop := ∃ m, (s.take m).Pairwise (· ≤ ·) ∧ (s.drop m).Pairwise (· ≥ ·)

def fok (f : Fin 3) (b : Fin 2) : Prop := ¬ (f = 2 ∧ b = 1)
instance (f : Fin 3) (b : Fin 2) : Decidable (fok f b) := by unfold fok; infer_instance
def fnx (f : Fin 3) (b : Fin 2) : Fin 3 := if b = 1 then 1 else if f = 0 then 0 else 2

def runOK : Fin 3 → List (Fin 2) → Prop
  | _, [] => True
  | f, b :: l => fok f b ∧ runOK (fnx f b) l

def lmap (l : List (Fin 2)) : List ℕ := l.map Fin.val

def spec : Fin 3 → List (Fin 2) → Prop
  | 0, l => KUni (lmap l)
  | 1, l => (lmap l).Pairwise (· ≥ ·)
  | 2, l => ∀ b ∈ l, b = 0

theorem pw_const (l : List ℕ) (c : ℕ) (h : ∀ x ∈ l, x = c) : l.Pairwise (· ≥ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    rw [h x (List.mem_cons_of_mem _ hx), h a (List.mem_cons_self)]

theorem kuni0 (s : List ℕ) : KUni (0 :: s) ↔ KUni s := by
  constructor
  · rintro ⟨m, h1, h2⟩
    cases m with
    | zero =>
      simp only [List.drop_zero, List.pairwise_cons] at h2
      exact ⟨0, by simp, by simpa using h2.2⟩
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.pairwise_cons] at h1 h2
      exact ⟨k, h1.2, h2⟩
  · rintro ⟨m, h1, h2⟩
    refine ⟨m + 1, ?_, ?_⟩
    · simp only [List.take_succ_cons, List.pairwise_cons]
      exact ⟨fun x _ => Nat.zero_le x, h1⟩
    · simpa using h2

theorem kuni1 (s : List ℕ) (hs : ∀ x ∈ s, x ≤ 1) : KUni (1 :: s) ↔ s.Pairwise (· ≥ ·) := by
  constructor
  · rintro ⟨m, h1, h2⟩
    cases m with
    | zero =>
      simp only [List.drop_zero, List.pairwise_cons] at h2
      exact h2.2
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.pairwise_cons] at h1 h2
      rw [← List.take_append_drop k s, List.pairwise_append]
      refine ⟨pw_const _ 1 (fun x hx => ?_), h2, fun a ha b hb => ?_⟩
      · have := h1.1 x hx
        have := hs x (List.mem_of_mem_take hx)
        omega
      · have := h1.1 a ha
        have := hs a (List.mem_of_mem_take ha)
        have := hs b (List.mem_of_mem_drop hb)
        omega
  · intro h
    refine ⟨0, by simp, ?_⟩
    simp only [List.drop_zero, List.pairwise_cons]
    exact ⟨fun x hx => hs x hx, h⟩

theorem ge1 (s : List ℕ) (hs : ∀ x ∈ s, x ≤ 1) : (1 :: s).Pairwise (· ≥ ·) ↔ s.Pairwise (· ≥ ·) := by
  rw [List.pairwise_cons]
  exact ⟨fun h => h.2, fun h => ⟨fun x hx => hs x hx, h⟩⟩

theorem ge0 (s : List ℕ) : (0 :: s).Pairwise (· ≥ ·) ↔ ∀ x ∈ s, x = 0 := by
  rw [List.pairwise_cons]
  exact ⟨fun h x hx => by have := h.1 x hx; omega,
    fun h => ⟨fun x hx => by have := h x hx; omega, pw_const s 0 h⟩⟩

theorem lmap_le (l : List (Fin 2)) : ∀ x ∈ lmap l, x ≤ 1 := by
  intro x hx
  simp only [lmap, List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  have := b.2
  omega

theorem lz (l : List (Fin 2)) : (∀ b ∈ l, b = 0) ↔ ∀ x ∈ lmap l, x = 0 := by
  constructor
  · intro h x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    simp [h b hb]
  · intro h b hb
    have := h b (List.mem_map_of_mem hb)
    exact Fin.ext (by simpa using this)

theorem runOK_iff : ∀ (l : List (Fin 2)) (f : Fin 3), runOK f l ↔ spec f l := by
  intro l
  induction l with
  | nil =>
    intro f
    fin_cases f
    · exact ⟨fun _ => ⟨0, by simp [lmap]⟩, fun _ => trivial⟩
    · exact ⟨fun _ => by simp [spec, lmap], fun _ => trivial⟩
    · exact ⟨fun _ => by simp [spec], fun _ => trivial⟩
  | cons b l ih =>
    intro f
    have hl := lmap_le l
    fin_cases f <;> fin_cases b
    · have h1 : fnx 0 0 = 0 := by decide
      have h2 : fok 0 0 := by decide
      show (fok 0 0 ∧ runOK (fnx 0 0) l) ↔ KUni ((0:ℕ) :: lmap l)
      rw [h1, kuni0]
      exact ⟨fun h => (ih 0).mp h.2, fun h => ⟨h2, (ih 0).mpr h⟩⟩
    · have h1 : fnx 0 1 = 1 := by decide
      have h2 : fok 0 1 := by decide
      show (fok 0 1 ∧ runOK (fnx 0 1) l) ↔ KUni ((1:ℕ) :: lmap l)
      rw [h1, kuni1 _ hl]
      exact ⟨fun h => (ih 1).mp h.2, fun h => ⟨h2, (ih 1).mpr h⟩⟩
    · have h1 : fnx 1 0 = 2 := by decide
      have h2 : fok 1 0 := by decide
      show (fok 1 0 ∧ runOK (fnx 1 0) l) ↔ ((0:ℕ) :: lmap l).Pairwise (· ≥ ·)
      rw [h1, ge0, ← lz]
      exact ⟨fun h => (ih 2).mp h.2, fun h => ⟨h2, (ih 2).mpr h⟩⟩
    · have h1 : fnx 1 1 = 1 := by decide
      have h2 : fok 1 1 := by decide
      show (fok 1 1 ∧ runOK (fnx 1 1) l) ↔ ((1:ℕ) :: lmap l).Pairwise (· ≥ ·)
      rw [h1, ge1 _ hl]
      exact ⟨fun h => (ih 1).mp h.2, fun h => ⟨h2, (ih 1).mpr h⟩⟩
    · have h1 : fnx 2 0 = 2 := by decide
      have h2 : fok 2 0 := by decide
      show (fok 2 0 ∧ runOK (fnx 2 0) l) ↔ ∀ x ∈ (0 :: l : List (Fin 2)), x = 0
      rw [h1, List.forall_mem_cons]
      exact ⟨fun h => ⟨rfl, (ih 2).mp h.2⟩, fun h => ⟨h2, (ih 2).mpr h.2⟩⟩
    · show (fok 2 1 ∧ runOK (fnx 2 1) l) ↔ ∀ x ∈ (1 :: l : List (Fin 2)), x = 0
      constructor
      · intro h; exact absurd ⟨rfl, rfl⟩ h.1
      · intro h; exact absurd (h 1 List.mem_cons_self) (by decide)
end flags


section extra

instance rokDec : ∀ (f : Fin 3) (l : List (Fin 2)), Decidable (runOK f l)
  | f, [] => isTrue trivial
  | f, b :: l => by
    haveI := rokDec (fnx f b) l
    unfold runOK; infer_instance

def pbk (f : Fin 3 → Fin 3) : Fin 3 → Fin 2 := fun j => if f j = 1 then 1 else 0
def nxk (f : Fin 3 → Fin 3) (c : Fin 3 → Fin 2) : Fin 3 → Fin 3 := fun j => fnx (f j) (c j)

theorem pbk_nxk (f : Fin 3 → Fin 3) (c : Fin 3 → Fin 2) : pbk (nxk f c) = c := by
  funext j
  unfold pbk nxk fnx
  have := (c j).2
  by_cases h : c j = 1
  · simp [h]
  · have : c j = 0 := by omega
    simp [this]
    split_ifs <;> decide

theorem uni_run (l : List (Fin 2)) : KUni (l.map Fin.val) ↔ runOK 0 l := by
  rw [runOK_iff]; exact Iff.rfl

theorem mono3 (v : Fin 3 → Fin 2) : Monotone v ↔ (v 0 ≤ v 1 ∧ v 1 ≤ v 2) := by
  constructor
  · intro h; exact ⟨h (by decide), h (by decide)⟩
  · rintro ⟨h1, h2⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact h1
    · exact le_trans h1 h2
    · exact h2

end extra


section finuni

def specF : Fin 3 → ∀ {L : ℕ}, (Fin L → Fin 2) → Prop
  | 0, _, g => ∀ a b c : Fin _, a < b → b < c → ¬ (g b < g a ∧ g b < g c)
  | 1, _, g => ∀ a b : Fin _, a < b → ¬ (g a < g b)
  | 2, _, g => ∀ a, g a = 0

theorem specF_nil (f : Fin 3) (g : Fin 0 → Fin 2) : specF f g := by
  fin_cases f
  · intro a; exact a.elim0
  · intro a; exact a.elim0
  · intro a; exact a.elim0

theorem sF0_0 {L : ℕ} (g : Fin (L + 1) → Fin 2) (h : g 0 = 0) :
    specF 0 g ↔ specF 0 (fun i => g i.succ) := by
  simp [specF, Fin.forall_fin_succ, h]

theorem sF0_1 {L : ℕ} (g : Fin (L + 1) → Fin 2) (h : g 0 = 1) :
    specF 0 g ↔ specF 1 (fun i => g i.succ) := by
  simp only [specF, Fin.forall_fin_succ, h]
  simp
  constructor
  · rintro ⟨h1, _⟩ a b hab
    by_cases ha : g a.succ = 0
    · exact h1 a b hab ha
    · have := (g b.succ).2
      have := (g a.succ).2
      have hv : (g a.succ).val ≠ 0 := fun hh => ha (Fin.ext hh)
      rw [Fin.le_def]; omega
  · intro h
    exact ⟨fun i j hij _ => h i j hij, fun i j k hij hjk _ => h j k hjk⟩

theorem sF1_1 {L : ℕ} (g : Fin (L + 1) → Fin 2) (h : g 0 = 1) :
    specF 1 g ↔ specF 1 (fun i => g i.succ) := by
  simp [specF, Fin.forall_fin_succ, h]
  intro _ i
  have := (g i.succ).2
  exact Fin.le_def.mpr (by simp; omega)

theorem sF1_0 {L : ℕ} (g : Fin (L + 1) → Fin 2) (h : g 0 = 0) :
    specF 1 g ↔ specF 2 (fun i => g i.succ) := by
  simp [specF, Fin.forall_fin_succ, h]
  intro hh i j _
  rw [hh i, hh j]

theorem sF2_0 {L : ℕ} (g : Fin (L + 1) → Fin 2) (h : g 0 = 0) :
    specF 2 g ↔ specF 2 (fun i => g i.succ) := by
  simp [specF, Fin.forall_fin_succ, h]

theorem sF2_1 {L : ℕ} (g : Fin (L + 1) → Fin 2) (h : g 0 = 1) : ¬ specF 2 g := by
  intro hh; have := hh 0; simp [h] at this

theorem runF : ∀ (L : ℕ) (f : Fin 3) (g : Fin L → Fin 2), runOK f (List.ofFn g) ↔ specF f g := by
  intro L
  induction L with
  | zero => intro f g; simp only [List.ofFn_zero, runOK]; exact ⟨fun _ => specF_nil f g, fun _ => trivial⟩
  | succ L ih =>
    intro f g
    rw [List.ofFn_succ, runOK]
    have hg : g 0 = 0 ∨ g 0 = 1 := by
      have := (g 0).2
      rcases Fin.exists_fin_two.mp ⟨g 0, rfl⟩ with h | h <;> simp [h]
    rcases hg with h | h
    · rw [h]
      fin_cases f
      · have h1 : fnx 0 0 = 0 := by decide
        have h2 : fok 0 0 := by decide
        show (fok 0 0 ∧ runOK (fnx 0 0) (List.ofFn fun i => g i.succ)) ↔ specF 0 g
        rw [sF0_0 g h, ← ih 0 (fun i => g i.succ), h1]
        exact ⟨fun hh => hh.2, fun hh => ⟨h2, hh⟩⟩
      · have h1 : fnx 1 0 = 2 := by decide
        have h2 : fok 1 0 := by decide
        show (fok 1 0 ∧ runOK (fnx 1 0) (List.ofFn fun i => g i.succ)) ↔ specF 1 g
        rw [sF1_0 g h, ← ih 2 (fun i => g i.succ), h1]
        exact ⟨fun hh => hh.2, fun hh => ⟨h2, hh⟩⟩
      · have h1 : fnx 2 0 = 2 := by decide
        have h2 : fok 2 0 := by decide
        show (fok 2 0 ∧ runOK (fnx 2 0) (List.ofFn fun i => g i.succ)) ↔ specF 2 g
        rw [sF2_0 g h, ← ih 2 (fun i => g i.succ), h1]
        exact ⟨fun hh => hh.2, fun hh => ⟨h2, hh⟩⟩
    · rw [h]
      fin_cases f
      · have h1 : fnx 0 1 = 1 := by decide
        have h2 : fok 0 1 := by decide
        show (fok 0 1 ∧ runOK (fnx 0 1) (List.ofFn fun i => g i.succ)) ↔ specF 0 g
        rw [sF0_1 g h, ← ih 1 (fun i => g i.succ), h1]
        exact ⟨fun hh => hh.2, fun hh => ⟨h2, hh⟩⟩
      · have h1 : fnx 1 1 = 1 := by decide
        have h2 : fok 1 1 := by decide
        show (fok 1 1 ∧ runOK (fnx 1 1) (List.ofFn fun i => g i.succ)) ↔ specF 1 g
        rw [sF1_1 g h, ← ih 1 (fun i => g i.succ), h1]
        exact ⟨fun hh => hh.2, fun hh => ⟨h2, hh⟩⟩
      · constructor
        · intro hh; exact absurd ⟨rfl, rfl⟩ hh.1
        · intro hh; exact absurd hh (sF2_1 g h)

theorem uniF_run {L : ℕ} (g : Fin L → Fin 2) :
    (∀ a b c : Fin L, a < b → b < c → ¬ (g b < g a ∧ g b < g c)) ↔ runOK 0 (List.ofFn g) := by
  rw [runF]; rfl

end finuni


section win

abbrev Col := Fin 3 → Fin 2

def Anti (q c : Col) : Prop := c 0 ≤ q 1 ∧ c 1 ≤ q 2
instance (q c : Col) : Decidable (Anti q c) := by unfold Anti; infer_instance
def TriD (a b c : Col) : Prop := True
instance (a b c : Col) : Decidable (TriD a b c) := by unfold TriD; infer_instance

def Win : List Col → Prop
  | a :: b :: c :: t => TriD a b c ∧ Win (b :: c :: t)
  | _ => True

def TC : Col → Col → List Col → Prop
  | _, _, [] => True
  | u, v, w :: l => TriD u v w ∧ TC v w l

def PCL : List Col → Prop
  | a :: b :: t => Anti a b ∧ PCL (b :: t)
  | _ => True

def PC : Col → List Col → Prop
  | _, [] => True
  | q, w :: l => Anti q w ∧ PC w l

theorem tc_win : ∀ (l : List Col) (u v : Col), TC u v l ↔ Win (u :: v :: l) := by
  intro l
  induction l with
  | nil => intro u v; simp [TC, Win]
  | cons w l ih =>
    intro u v
    rw [TC, ih]
    rfl

theorem pc_pcl : ∀ (l : List Col) (q : Col), PC q l ↔ PCL (q :: l) := by
  intro l
  induction l with
  | nil => intro q; simp [PC, PCL]
  | cons w l ih =>
    intro q
    rw [PC, ih]
    rfl

theorem tri0 (b c : Col) : TriD (fun _ => 0) b c := trivial

theorem tc_true : ∀ (l : List Col) (u v : Col), TC u v l := by
  intro l
  induction l with
  | nil => intro u v; trivial
  | cons w l ih => intro u v; exact ⟨trivial, ih _ _⟩

theorem win_zero (c : Col) (l : List Col) : Win ((fun _ => 0) :: c :: l) ↔ Win (c :: l) := by
  cases l with
  | nil => simp [Win]
  | cons d r =>
    show (TriD (fun _ => 0) c d ∧ Win (c :: d :: r)) ↔ Win (c :: d :: r)
    exact ⟨fun h => h.2, fun h => ⟨tri0 c d, h⟩⟩

theorem win_idx : ∀ l : List Col, Win l ↔
    ∀ (j : ℕ) (h : j + 2 < l.length), TriD l[j] l[j + 1] l[j + 2] := by
  intro l
  induction l with
  | nil => simp [Win]
  | cons a t ih =>
    cases t with
    | nil => simp [Win]
    | cons b t' =>
      cases t' with
      | nil => simp [Win]
      | cons c r =>
        have ih' := ih
        rw [show Win (a :: b :: c :: r) ↔ TriD a b c ∧ Win (b :: c :: r) from Iff.rfl, ih']
        constructor
        · rintro ⟨h0, h1⟩ j hj
          cases j with
          | zero => exact h0
          | succ j => exact h1 j (by simpa using hj)
        · intro h
          refine ⟨h 0 (by simp), fun j hj => ?_⟩
          exact h (j + 1) (by simpa using hj)

theorem pcl_idx : ∀ l : List Col, PCL l ↔
    ∀ (j : ℕ) (h : j + 1 < l.length), Anti l[j] l[j + 1] := by
  intro l
  induction l with
  | nil => simp [PCL]
  | cons a t ih =>
    cases t with
    | nil => simp [PCL]
    | cons b t' =>
      rw [show PCL (a :: b :: t') ↔ Anti a b ∧ PCL (b :: t') from Iff.rfl, ih]
      constructor
      · rintro ⟨h0, h1⟩ j hj
        cases j with
        | zero => exact h0
        | succ j => exact h1 j (by simpa using hj)
      · intro h
        refine ⟨h 0 (by simp), fun j hj => ?_⟩
        exact h (j + 1) (by simpa using hj)

end win

section ofn

theorem card_ofFn {A : Type} (n : ℕ) (P : List A → Prop) :
    Nat.card {y : Fin n → A // P (List.ofFn y)} = Nat.card {l : List A // l.length = n ∧ P l} := by
  apply Nat.card_congr
  exact
    { toFun := fun y => ⟨List.ofFn y.1, by simp, y.2⟩
      invFun := fun l => ⟨fun i => l.1.get (i.cast l.2.1.symm), by
        have : List.ofFn (fun i : Fin n => l.1.get (i.cast l.2.1.symm)) = l.1 := by
          apply List.ext_getElem
          · simp [l.2.1]
          · intro i h1 h2; simp
        rw [this]; exact l.2.2⟩
      left_inv := by
        intro y; apply Subtype.ext; funext i; simp
      right_inv := by
        intro l; apply Subtype.ext
        apply List.ext_getElem
        · simp [l.2.1]
        · intro i h1 h2; simp }

end ofn

open PowerSeries in
theorem gf_gen (b : ℕ → ℚ) (m q : ℕ) (d p : ℕ → ℚ) (D N : PowerSeries ℚ)
    (hD : D = ∑ j ∈ Finset.range (m + 1), C (d j) * X ^ j)
    (hN : N = ∑ j ∈ Finset.range (q + 1), C (p j) * X ^ j) (hD0 : d 0 ≠ 0) (hp : ∀ n, q < n → p n = 0)
    (hb : ∀ n, ∑ j ∈ Finset.range (m + 1), d j * (if j ≤ n then b (n - j) else 0) =
      if n ≤ q then p n else 0) :
    mk b = N * D⁻¹ := by
  have hc : constantCoeff D ≠ 0 := by
    rw [hD]
    simp only [map_sum, map_mul, map_pow, constantCoeff_C, constantCoeff_X]
    rw [Finset.sum_eq_single 0]
    · simpa using hD0
    · intro j _ hj; simp [hj]
    · intro h; exfalso; exact h (by simp)
  rw [eq_mul_inv_iff_mul_eq hc, hD, hN]
  ext n
  simp only [Finset.mul_sum, map_sum]
  have : ∀ j ∈ Finset.range (m + 1), coeff n (mk b * (C (d j) * X ^ j)) =
      d j * (if j ≤ n then b (n - j) else 0) := by
    intro j _
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp
  rw [Finset.sum_congr rfl this, hb n]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · by_cases h : n ≤ q
    · simp [h]
    · simp [h, hp n (by omega)]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; simp at h; simp [hp n (by omega)]



def stepOK : Option Col → Col → Col → Prop
  | none, _, _ => True
  | some q, u, c => Anti q c ∧ TriD u q c
instance : ∀ (p : Option Col) (u c : Col), Decidable (stepOK p u c)
  | none, _, _ => isTrue trivial
  | some q, u, c => inferInstanceAs (Decidable (Anti q c ∧ TriD u q c))
def prevU : Option Col → Col := fun _ => fun _ => 0

abbrev SS := (Fin 3 → Fin 3) × Option Col × Col

def okP (s : SS) (c : Fin 3 → Fin 2) : Prop :=
  (∀ i, fok (s.1 i) (c i)) ∧ stepOK s.2.1 s.2.2 c
instance (s : SS) (c : Fin 3 → Fin 2) : Decidable (okP s c) := by unfold okP; infer_instance
def nxP (s : SS) (c : Fin 3 → Fin 2) : SS := (nxk s.1 c, some c, prevU s.2.1)

def G : Option Col → Col → List Col → Prop
  | _, _, [] => True
  | p, u, c :: l => stepOK p u c ∧ G (some c) (prevU p) l

theorem acc_iff : ∀ (l : List Col) (s : SS),
    RunAcc okP nxP s l ↔ ((∀ i, runOK (s.1 i) (l.map (fun c => c i))) ∧ G s.2.1 s.2.2 l) := by
  intro l
  induction l with
  | nil => intro s; simp [RunAcc, runOK, G]
  | cons a l ih =>
    intro s
    simp only [RunAcc, ih, nxP, pbk_nxk, okP, List.map_cons, runOK, forall_and, G, nxk]
    constructor
    · rintro ⟨⟨h1, h2⟩, h4, h5⟩
      exact ⟨⟨h1, h4⟩, h2, h5⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      exact ⟨⟨h1, h2⟩, h4, h5⟩

theorem G_some (q u : Col) : ∀ l : List Col, G (some q) u l ↔ TC u q l ∧ PC q l := by
  intro l
  induction l generalizing q u with
  | nil => simp [G, TC, PC]
  | cons c l ih =>
    simp only [G, stepOK, ih, prevU, PC, tc_true, true_and, and_true, TC]
    tauto

theorem G_none (l : List Col) : G none (fun _ => 0) l ↔ Win l ∧ PCL l := by
  cases l with
  | nil => simp [G, Win, PCL]
  | cons c l =>
    simp only [G, stepOK, true_and, G_some, prevU]
    rw [show prevU none = (fun _ => 0) from rfl, tc_win, win_zero, ← pc_pcl]

def s0 : SS := (fun _ => 0, none, fun _ => 0)
def cdn (c : Col) : ℕ := (c 0 : ℕ) + 2 * (c 1 : ℕ) + 4 * (c 2 : ℕ)
def code (s : SS) : ℕ := s.1 0 + 3 * s.1 1 + 9 * s.1 2 + 27 * ((match s.2.1 with | none => 0 | some c => 1 + cdn c) + 9 * cdn s.2.2)

theorem sol_iff {n : ℕ} (x : Fin 3 → Fin n → Fin 2) :
    good x ↔ RunAcc okP nxP s0 (List.ofFn fun j i => x i j) := by
  rw [acc_iff]
  change _ ↔ _ ∧ G none (fun _ => 0) _
  unfold good
  have hrow : RowsUnimodal x ↔ ∀ i, runOK (s0.1 i) (List.map (fun c => c i) (List.ofFn fun j i => x i j)) := by
    have e : ∀ i, runOK (s0.1 i) (List.map (fun c => c i) (List.ofFn fun j i => x i j)) ↔ ∀ a b c : Fin n, a < b → b < c → ¬ (x i b < x i a ∧ x i b < x i c) := by
      intro i
      show runOK 0 _ ↔ _
      rw [List.map_ofFn]
      exact (uniF_run (x i)).symm
    simp only [e]
    unfold RowsUnimodal
    exact ⟨fun h i => h i, fun h i => h i⟩
  have hwin : Win (List.ofFn fun j i => x i j) := (win_idx _).2 (fun j h => trivial)
  have hanti : AntidiagsNondecreasing x ↔ PCL (List.ofFn fun j i => x i j) := by
    rw [pcl_idx]
    simp only [List.getElem_ofFn, List.length_ofFn]
    unfold AntidiagsNondecreasing Anti
    constructor
    · intro h j hj
      exact ⟨h 0 1 ⟨j + 1, by omega⟩ ⟨j, by omega⟩ (by simp) (by simp), h 1 2 ⟨j + 1, by omega⟩ ⟨j, by omega⟩ (by simp) (by simp)⟩
    · intro h i i' j j' hi hj
      obtain ⟨iv, hiv⟩ := i
      obtain ⟨iv', hiv'⟩ := i'
      obtain ⟨jv, hjv⟩ := j
      obtain ⟨jv', hjv'⟩ := j'
      simp only [Fin.val_mk] at hi hj
      have hh := h jv' (by omega)
      have e : jv = jv' + 1 := hj
      subst e
      have : iv = 0 ∨ iv = 1 := by omega
      rcases this with rfl | rfl
      · have : iv' = 1 := by omega
        subst this; exact hh.1
      · have : iv' = 2 := by omega
        subst this; exact hh.2
  rw [G_none]
  rw [← hrow, ← hanti]
  tauto

theorem a_eq (n : ℕ) : a n = V okP nxP n s0 := by
  have h1 : a n = Nat.card {x : Fin 3 → Fin n → Fin 2 // good x} := by
    unfold a; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1, ← cnt okP nxP n s0, ← card_ofFn n (fun l => RunAcc okP nxP s0 l)]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.piComm _) (fun x => by rw [sol_iff]; rfl))

def Tset (s : SS) : Prop := code s ∈ [27, 29, 33, 35, 45, 47, 51, 53, 55, 61, 79, 84, 102, 104, 112, 130, 144, 146, 150, 152, 172, 178, 201, 203, 229]
instance (s : SS) : Decidable (Tset s) := by unfold Tset; infer_instance
theorem hT : ∀ s a, Tset s → okP s a → Tset (nxP s a) := by decide +kernel
theorem hs0 : ∀ a, okP s0 a → Tset (nxP s0 a) := by decide +kernel
def cc : ℕ → ℤ := fun j => [0, -1, 7, -21, 35, -35, 21, -7, 1].getD j 0
theorem h0_27 : ∀ s, code s = 27 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_29 : ∀ s, code s = 29 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_33 : ∀ s, code s = 33 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_35 : ∀ s, code s = 35 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_45 : ∀ s, code s = 45 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_47 : ∀ s, code s = 47 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_51 : ∀ s, code s = 51 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_53 : ∀ s, code s = 53 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_55 : ∀ s, code s = 55 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_61 : ∀ s, code s = 61 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_79 : ∀ s, code s = 79 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_84 : ∀ s, code s = 84 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_102 : ∀ s, code s = 102 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_104 : ∀ s, code s = 104 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_112 : ∀ s, code s = 112 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_130 : ∀ s, code s = 130 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_144 : ∀ s, code s = 144 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_146 : ∀ s, code s = 146 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_150 : ∀ s, code s = 150 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_152 : ∀ s, code s = 152 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_172 : ∀ s, code s = 172 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_178 : ∀ s, code s = 178 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_201 : ∀ s, code s = 201 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_203 : ∀ s, code s = 203 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0_229 : ∀ s, code s = 229 → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by decide +kernel
theorem h0 : ∀ s, Tset s → ∑ j ∈ Finset.range (9), cc j * (V okP nxP (0 + j) s : ℤ) = 0 := by
  intro s hs
  simp only [Tset, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h0_27 s h
  · exact h0_29 s h
  · exact h0_33 s h
  · exact h0_35 s h
  · exact h0_45 s h
  · exact h0_47 s h
  · exact h0_51 s h
  · exact h0_53 s h
  · exact h0_55 s h
  · exact h0_61 s h
  · exact h0_79 s h
  · exact h0_84 s h
  · exact h0_102 s h
  · exact h0_104 s h
  · exact h0_112 s h
  · exact h0_130 s h
  · exact h0_144 s h
  · exact h0_146 s h
  · exact h0_150 s h
  · exact h0_152 s h
  · exact h0_172 s h
  · exact h0_178 s h
  · exact h0_201 s h
  · exact h0_203 s h
  · exact h0_229 s h
theorem hrecV (n : ℕ) : ∑ j ∈ Finset.range (9), cc j * (a (0 + n + 1 + j) : ℤ) = 0 := by
  have := rec_next okP nxP Tset hT 0 8 cc h0 s0 hs0 n
  simp only [a_eq]
  exact this
theorem hrecA (k : ℕ) : (a (0 + k + 1 + 8) : ℚ) = (1 : ℚ) * a (0 + k + 1 + 1) + (-7 : ℚ) * a (0 + k + 1 + 2) + (21 : ℚ) * a (0 + k + 1 + 3) + (-35 : ℚ) * a (0 + k + 1 + 4) + (35 : ℚ) * a (0 + k + 1 + 5) + (-21 : ℚ) * a (0 + k + 1 + 6) + (7 : ℚ) * a (0 + k + 1 + 7) := by
  have h := hrecV k
  have e0 : cc 0 = 0 := rfl
  have e1 : cc 1 = -1 := rfl
  have e2 : cc 2 = 7 := rfl
  have e3 : cc 3 = -21 := rfl
  have e4 : cc 4 = 35 := rfl
  have e5 : cc 5 = -35 := rfl
  have e6 : cc 6 = 21 := rfl
  have e7 : cc 7 = -7 := rfl
  have e8 : cc 8 = 1 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7, e8] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  linarith
theorem v1 : a 1 = 8 := by rw [a_eq]; decide +kernel
theorem v2 : a 2 = 36 := by rw [a_eq]; decide +kernel
theorem v3 : a 3 = 100 := by rw [a_eq]; decide +kernel
theorem v4 : a 4 = 228 := by rw [a_eq]; decide +kernel
theorem v5 : a 5 = 465 := by rw [a_eq]; decide +kernel
theorem v6 : a 6 = 879 := by rw [a_eq]; decide +kernel
theorem v7 : a 7 = 1568 := by rw [a_eq]; decide +kernel
theorem v8 : a 8 = 2668 := by rw [a_eq]; decide +kernel
def Pq (x : ℚ) : ℚ := (7/6 : ℚ) * x^1 + (2087/360 : ℚ) * x^2 + (13/16 : ℚ) * x^3 + (29/144 : ℚ) * x^4 + (1/48 : ℚ) * x^5 + (1/720 : ℚ) * x^6
theorem closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = Pq (n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 9
    · interval_cases n
      · rw [v1]; norm_num [Pq]
      · rw [v2]; norm_num [Pq]
      · rw [v3]; norm_num [Pq]
      · rw [v4]; norm_num [Pq]
      · rw [v5]; norm_num [Pq]
      · rw [v6]; norm_num [Pq]
      · rw [v7]; norm_num [Pq]
      · rw [v8]; norm_num [Pq]
    · obtain ⟨k, rfl⟩ : ∃ k, n = 0 + k + 1 + 8 := ⟨n - 9, by omega⟩
      rw [hrecA k]
      rw [ih (0 + k + 1 + 1) (by omega) (by omega)]
      rw [ih (0 + k + 1 + 2) (by omega) (by omega)]
      rw [ih (0 + k + 1 + 3) (by omega) (by omega)]
      rw [ih (0 + k + 1 + 4) (by omega) (by omega)]
      rw [ih (0 + k + 1 + 5) (by omega) (by omega)]
      rw [ih (0 + k + 1 + 6) (by omega) (by omega)]
      rw [ih (0 + k + 1 + 7) (by omega) (by omega)]
      push_cast
      simp only [Pq]
      ring
noncomputable def bq (n : ℕ) : ℚ := if n = 0 then 0 else (a n : ℚ)
theorem bq_closed (n : ℕ) (hn : 1 ≤ n) : bq n = Pq ((n : ℚ) + 0) := by
  unfold bq
  have := closed (n + 0) (by omega)
  push_cast at this
  first | (simp only [show n ≠ 0 by omega, if_false]; exact this) | exact this
theorem hbs_0 : ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ 0 then bq (0 - j) else 0) = if 0 ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD 0 0 else 0 := by
  simp [Finset.sum_range_succ, bq, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
theorem hbs_1 : ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ 1 then bq (1 - j) else 0) = if 1 ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD 1 0 else 0 := by
  simp [Finset.sum_range_succ, bq, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
theorem hbs_2 : ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ 2 then bq (2 - j) else 0) = if 2 ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD 2 0 else 0 := by
  simp [Finset.sum_range_succ, bq, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
theorem hbs_3 : ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ 3 then bq (3 - j) else 0) = if 3 ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD 3 0 else 0 := by
  simp [Finset.sum_range_succ, bq, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
theorem hbs_4 : ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ 4 then bq (4 - j) else 0) = if 4 ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD 4 0 else 0 := by
  simp [Finset.sum_range_succ, bq, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
theorem hbs_5 : ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ 5 then bq (5 - j) else 0) = if 5 ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD 5 0 else 0 := by
  simp [Finset.sum_range_succ, bq, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
theorem hbs_6 : ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ 6 then bq (6 - j) else 0) = if 6 ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD 6 0 else 0 := by
  simp [Finset.sum_range_succ, bq, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
theorem hbs_7 : ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ 7 then bq (7 - j) else 0) = if 7 ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD 7 0 else 0 := by
  simp [Finset.sum_range_succ, bq, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
theorem hb_all : ∀ n, ∑ j ∈ Finset.range (8), ([(1 : ℚ), (-7 : ℚ), (21 : ℚ), (-35 : ℚ), (35 : ℚ), (-21 : ℚ), (7 : ℚ), (-1 : ℚ)] : List ℚ).getD j 0 * (if j ≤ n then bq (n - j) else 0) = if n ≤ 6 then ([(0 : ℚ), (8 : ℚ), (-20 : ℚ), (16 : ℚ), (4 : ℚ), (-11 : ℚ), (4 : ℚ)] : List ℚ).getD n 0 else 0 := by
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact hbs_0
    · exact hbs_1
    · exact hbs_2
    · exact hbs_3
    · exact hbs_4
    · exact hbs_5
    · exact hbs_6
    · exact hbs_7
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    rw [if_neg (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have t0 : bq (k + 8 - 0) = Pq ((k : ℚ) + 8) := by
      rw [bq_closed _ (by omega), show k + 8 - 0 = k + 8 by omega]; push_cast; ring_nf
    have t1 : bq (k + 8 - 1) = Pq ((k : ℚ) + 7) := by
      rw [bq_closed _ (by omega), show k + 8 - 1 = k + 7 by omega]; push_cast; ring_nf
    have t2 : bq (k + 8 - 2) = Pq ((k : ℚ) + 6) := by
      rw [bq_closed _ (by omega), show k + 8 - 2 = k + 6 by omega]; push_cast; ring_nf
    have t3 : bq (k + 8 - 3) = Pq ((k : ℚ) + 5) := by
      rw [bq_closed _ (by omega), show k + 8 - 3 = k + 5 by omega]; push_cast; ring_nf
    have t4 : bq (k + 8 - 4) = Pq ((k : ℚ) + 4) := by
      rw [bq_closed _ (by omega), show k + 8 - 4 = k + 4 by omega]; push_cast; ring_nf
    have t5 : bq (k + 8 - 5) = Pq ((k : ℚ) + 3) := by
      rw [bq_closed _ (by omega), show k + 8 - 5 = k + 3 by omega]; push_cast; ring_nf
    have t6 : bq (k + 8 - 6) = Pq ((k : ℚ) + 2) := by
      rw [bq_closed _ (by omega), show k + 8 - 6 = k + 2 by omega]; push_cast; ring_nf
    have t7 : bq (k + 8 - 7) = Pq ((k : ℚ) + 1) := by
      rw [bq_closed _ (by omega), show k + 8 - 7 = k + 1 by omega]; push_cast; ring_nf
    rw [if_pos (show 0 ≤ k + 8 by omega), t0, if_pos (show 1 ≤ k + 8 by omega), t1, if_pos (show 2 ≤ k + 8 by omega), t2, if_pos (show 3 ≤ k + 8 by omega), t3, if_pos (show 4 ≤ k + 8 by omega), t4, if_pos (show 5 ≤ k + 8 by omega), t5, if_pos (show 6 ≤ k + 8 by omega), t6, if_pos (show 7 ≤ k + 8 by omega), t7]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Pq]
    ring
theorem recS (n : ℕ) (hn : 7 < n) : (a n : ℤ) = (7 : ℤ) * (a (n - 1) : ℤ) + (-21 : ℤ) * (a (n - 2) : ℤ) + (35 : ℤ) * (a (n - 3) : ℤ) + (-35 : ℤ) * (a (n - 4) : ℤ) + (21 : ℤ) * (a (n - 5) : ℤ) + (-7 : ℤ) * (a (n - 6) : ℤ) + (1 : ℤ) * (a (n - 7) : ℤ) := by
  by_cases hs : n ≤ 8
  · interval_cases n
    · norm_num [v1, v2, v3, v4, v5, v6, v7, v8]
  · push_neg at hs
    obtain ⟨k, rfl⟩ : ∃ k, n = 0 + k + 1 + 8 := ⟨n - 9, by omega⟩
    have e1 : 0 + k + 1 + 8 - 1 = 0 + k + 1 + 7 := by omega
    have e2 : 0 + k + 1 + 8 - 2 = 0 + k + 1 + 6 := by omega
    have e3 : 0 + k + 1 + 8 - 3 = 0 + k + 1 + 5 := by omega
    have e4 : 0 + k + 1 + 8 - 4 = 0 + k + 1 + 4 := by omega
    have e5 : 0 + k + 1 + 8 - 5 = 0 + k + 1 + 3 := by omega
    have e6 : 0 + k + 1 + 8 - 6 = 0 + k + 1 + 2 := by omega
    have e7 : 0 + k + 1 + 8 - 7 = 0 + k + 1 + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7]
    have h := hrecA k
    have h2 : (((a (0 + k + 1 + 8) : ℤ)) : ℚ) = (((7 : ℤ) * (a (0 + k + 1 + 7) : ℤ) + (-21 : ℤ) * (a (0 + k + 1 + 6) : ℤ) + (35 : ℤ) * (a (0 + k + 1 + 5) : ℤ) + (-35 : ℤ) * (a (0 + k + 1 + 4) : ℤ) + (21 : ℤ) * (a (0 + k + 1 + 3) : ℤ) + (-7 : ℤ) * (a (0 + k + 1 + 2) : ℤ) + (1 : ℤ) * (a (0 + k + 1 + 1) : ℤ) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2


theorem gf_main : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X * (8 - 20 * PowerSeries.X + 16 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 - 11 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 5) := by
  have h : PowerSeries.mk bq = (PowerSeries.X * (8 - 20 * PowerSeries.X + 16 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 - 11 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 5)) * ((1 - PowerSeries.X) ^ 7)⁻¹ := by
    apply gf_gen bq 7 6 (fun j => [(1 : ℚ), -7, 21, -35, 35, -21, 7, -1].getD j 0) (fun j => [(0 : ℚ), 8, -20, 16, 4, -11, 4].getD j 0)
    · simp [Finset.sum_range_succ, map_ofNat PowerSeries.C]
      ring
    · simp [Finset.sum_range_succ, map_ofNat PowerSeries.C]
      ring
    · norm_num
    · intro n hn
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    · exact hb_all
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at h
  exact h

end OMA.S_oeis_a224410

theorem OMA.solution : type_of% @OMA.S_oeis_a224410.main := by
  refine ⟨OMA.S_oeis_a224410.gf_main, ?_⟩
  intro n hn
  have := OMA.S_oeis_a224410.recS n hn
  linarith
