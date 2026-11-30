import OMAStatements.S_mo_181826
import Mathlib

theorem two0_aux : (2 : ZMod 2) = 0 := by decide

theorem crossing_append_aux {α : Type*} [DecidableEq α] (a b : α) (u v : List α) :
    OMA.S_mo_181826.crossing a b (u ++ v) = OMA.S_mo_181826.crossing a b u
      + OMA.S_mo_181826.crossing a b v
      + OMA.S_mo_181826.parity b u * OMA.S_mo_181826.parity a v := by
  induction u with
  | nil => simp [OMA.S_mo_181826.crossing, OMA.S_mo_181826.parity]
  | cons x u ih =>
    by_cases h : x = b
    · subst h
      simp only [List.cons_append, OMA.S_mo_181826.crossing, if_true, ih]
      have : OMA.S_mo_181826.parity x (x :: u) = OMA.S_mo_181826.parity x u + 1 := by
        simp [OMA.S_mo_181826.parity, List.count_cons]
      have h2 : OMA.S_mo_181826.parity a (u ++ v) = OMA.S_mo_181826.parity a u + OMA.S_mo_181826.parity a v := by
        simp [OMA.S_mo_181826.parity, List.count_append]
      rw [this, h2]; ring
    · have : OMA.S_mo_181826.parity b (x :: u) = OMA.S_mo_181826.parity b u := by
        simp [OMA.S_mo_181826.parity, List.count_cons, h]
      simp only [List.cons_append, OMA.S_mo_181826.crossing, if_neg h, ih, this]; ring

theorem parity_append_aux {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    OMA.S_mo_181826.parity a (u ++ v) = OMA.S_mo_181826.parity a u + OMA.S_mo_181826.parity a v := by
  simp [OMA.S_mo_181826.parity, List.count_append]

theorem word_cross {n : ℕ} (e : Fin n × Fin n) (he : e.1 < e.2) (a b : Fin n) (hab : a < b) :
    OMA.S_mo_181826.crossing a b [e.1, e.2, e.1, e.2] = if e = (a, b) then 1 else 0 := by
  obtain ⟨c, d⟩ := e
  simp only at he
  have hcd : c ≠ d := ne_of_lt he
  have hab' : a ≠ b := ne_of_lt hab
  have hba : b ≠ a := hab'.symm
  have hn1 := lt_asymm hab
  have hn2 := lt_asymm he
  by_cases h1 : c = a <;> by_cases h2 : d = b <;> by_cases h3 : c = b <;> by_cases h4 : d = a <;> simp_all [OMA.S_mo_181826.crossing, OMA.S_mo_181826.parity, List.count_cons, Prod.ext_iff, two0_aux]


theorem word_par {n : ℕ} (e : Fin n × Fin n) (he : e.1 < e.2) (a : Fin n) :
    OMA.S_mo_181826.parity a [e.1, e.2, e.1, e.2] = 0 := by
  obtain ⟨c, d⟩ := e
  simp only at he
  have hcd : c ≠ d := ne_of_lt he
  by_cases h1 : c = a <;> by_cases h2 : d = a <;> simp_all [OMA.S_mo_181826.parity, List.count_cons, two0_aux]


theorem Ew_prop {n : ℕ} (l : List (Fin n × Fin n)) (hl : l.Nodup) (hlt : ∀ e ∈ l, e.1 < e.2) :
    (∀ a, OMA.S_mo_181826.parity a (l.flatMap (fun e => [e.1, e.2, e.1, e.2])) = 0) ∧
    ∀ a b, a < b → OMA.S_mo_181826.crossing a b (l.flatMap (fun e => [e.1, e.2, e.1, e.2]))
      = if (a, b) ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [OMA.S_mo_181826.crossing, OMA.S_mo_181826.parity]
  | cons e l ih =>
    have hn := List.nodup_cons.mp hl
    have ih' := ih hn.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
    have he := hlt e (List.mem_cons_self ..)
    constructor
    · intro a
      rw [List.flatMap_cons, parity_append_aux, word_par e he, ih'.1]; simp
    · intro a b hab
      rw [List.flatMap_cons, crossing_append_aux, word_cross e he a b hab, ih'.2 a b hab, ih'.1]
      by_cases h : e = (a, b)
      · subst h
        have : (a, b) ∉ l := hn.1
        simp [this]
      · have h' : (a, b) ≠ e := fun x => h x.symm
        simp [h, h']

theorem par_pair {α : Type*} [DecidableEq α] (a c : α) :
    OMA.S_mo_181826.parity a [c, c] = 0 := by
  by_cases h : c = a <;> simp [OMA.S_mo_181826.parity, List.count_cons, h, two0_aux]


theorem F_gen {α : Type*} [DecidableEq α] (m : List α) :
    (∀ a, OMA.S_mo_181826.parity a (m.flatMap (fun c => [c, c])) = 0) ∧
    ∀ a b, a ≠ b → OMA.S_mo_181826.crossing a b (m.flatMap (fun c => [c, c])) = 0 := by
  induction m with
  | nil => simp [OMA.S_mo_181826.crossing, OMA.S_mo_181826.parity]
  | cons c m ih =>
    constructor
    · intro a
      rw [List.flatMap_cons, parity_append_aux, par_pair, ih.1]; simp
    · intro a b hab
      rw [List.flatMap_cons, crossing_append_aux, ih.2 a b hab, par_pair, zero_mul]
      by_cases h : c = b
      · subst h
        simp [OMA.S_mo_181826.crossing, OMA.S_mo_181826.parity, List.count_cons, hab.symm]
      · simp [OMA.S_mo_181826.crossing, h]

theorem OMA.solution : type_of% @OMA.S_mo_181826.main := by
  intro n edges hedges
  classical
  let l := edges.toList
  have hnd : l.Nodup := Finset.nodup_toList edges
  have hlt : ∀ e ∈ l, e.1 < e.2 := fun e he => hedges e (by simpa [l] using he)
  obtain ⟨hp, hc⟩ := Ew_prop l hnd hlt
  let F : List (Fin n) := (List.finRange n).flatMap (fun c => [c, c])
  let E := l.flatMap (fun e => [e.1, e.2, e.1, e.2])
  have hFp : ∀ a, OMA.S_mo_181826.parity a F = 0 := by
    exact (F_gen _).1
  have hFc : ∀ a b, a < b → OMA.S_mo_181826.crossing a b F = 0 := by
    exact fun a b hab => (F_gen _).2 a b (ne_of_lt hab)
  refine ⟨E ++ F, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_⟩
    · simp [F]
    · rw [parity_append_aux, hp, hFp]; simp
  · intro a b hab
    rw [crossing_append_aux, hc a b hab, hFc a b hab, hFp, mul_zero]
    simp [l]
