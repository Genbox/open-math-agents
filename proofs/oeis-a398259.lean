import OMAStatements.S_oeis_a398259
import Mathlib.Data.List.Dedup

open OMA.S_oeis_a398259

-- As in the original disproof, freeze the relevant history at index 770.
-- Compute it directly and check all possible continuations over the last 83 steps.
private def fixed (s : ℕ) := lookup s (state 770).history
private def advance (n v : ℕ) :=
  let m := fixed (digitSum v)
  if m = 0 then 0 else n-m
private def start : ℕ := 700000359
private def layer : ℕ → List ℕ
  | 0 => List.range' (start-689) 688
  | t+1 => ((layer t).map (advance (start+t))).eraseDups

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem certificate : (state 770).value = 172 ∧
    (∀ i : Fin 82, fixed i.val ≤ 688) ∧ layer 83 = [0] := by decide +kernel

private theorem small (k f v : ℕ) (h : v < 10^k) : sumAux f v ≤ 9*k := by
  induction k generalizing f v with
  | zero =>
    have : v = 0 := by omega
    subst v
    cases f <;> simp [sumAux]
  | succ k ih =>
    cases f with
    | zero => simp [sumAux]
    | succ f =>
      rw [pow_succ] at h
      have := ih f (v/10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr h)
      rw [sumAux]
      split <;> omega

private def Stable (n : ℕ) :=
  81 < (state n).value ∧ n-689 ≤ (state n).value ∧ (state n).value ≤ n-2 ∧
  ∀ s < 82, lookup s (state n).history = fixed s

private theorem update (n : ℕ) (lo : 770 ≤ n) (hi : n < 700000442)
    (hs : Stable n) (nz : (state (n+1)).value ≠ 0) :
    Stable (n+1) ∧ (state (n+1)).value = advance n (state n).value := by
  obtain ⟨hv, _, hu, hist⟩ := hs
  have key : digitSum (state n).value < 82 :=
    Nat.lt_succ_of_le (small 9 _ _ (by change _ < 1000000000; omega))
  have cap : fixed (digitSum (state n).value) ≤ 688 := certificate.2.1 ⟨_,key⟩
  have eq : state (n+1) = ⟨advance n (state n).value, ((state n).value,n)::(state n).history⟩ := by
    rw [state, if_neg (by omega : n ≠ 0)]
    simp only [step, hist _ key, advance]
  unfold Stable
  rw [eq] at nz ⊢
  have bounds (m : ℕ) (hm : m ≤ 688) (h : (if m = 0 then 0 else n-m) ≠ 0) :
      let v := if m = 0 then 0 else n-m
      81 < v ∧ n+1-689 ≤ v ∧ v ≤ n+1-2 := by
    split at h
    · exact (h rfl).elim
    · rename_i hne
      rw [if_neg hne]
      dsimp
      omega
  obtain ⟨a,b,c⟩ := bounds _ cap nz
  refine ⟨⟨a,b,c,?_⟩, rfl⟩
  intro s hs
  simp only [lookup, if_neg (by omega : s ≠ (state n).value), hist s hs]

private theorem finalZero (v : ℕ → ℕ) (l : start-689 ≤ v start) (u : v start ≤ start-2)
    (step : ∀ t < 83, v (start+t+1) = advance (start+t) (v (start+t))) :
    v (start+83) = 0 := by
  have stay (t : ℕ) (ht : t ≤ 83) : v (start+t) ∈ layer t := by
    induction t with
    | zero =>
      change v start ∈ List.range' (start-689) 688
      apply List.mem_range'.mpr
      exact ⟨v start - (start-689),by unfold start at *; omega,by unfold start at *; omega⟩
    | succ t ih =>
      rw [← Nat.add_assoc, step t ht, layer]
      exact List.mem_eraseDups.mpr (List.mem_map_of_mem (ih (by omega)))
  have last := stay 83 le_rfl
  rw [certificate.2.2, List.mem_singleton] at last
  exact last

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a398259.main) := by
  intro h
  have nz (n : ℕ) (hn : 541 < n) : (state n).value ≠ 0 := by
    intro z
    have mem : n ∈ claimed := h ▸ (show n ∈ {j : ℕ | 0 < j ∧ (state j).value = 0} from ⟨by omega,z⟩)
    simp only [claimed, Set.mem_insert_iff, Set.mem_singleton_iff] at mem
    omega
  have stable (n : ℕ) (lo : 770 ≤ n) (hi : n ≤ 700000442) : Stable n := by
    induction n, lo using Nat.le_induction with
    | base =>
      unfold Stable
      rw [certificate.1]
      exact ⟨by decide, by decide, by decide, fun _ _ => rfl⟩
    | succ j hj ih =>
      exact (update j hj hi (ih (by omega)) (nz _ (by omega))).1
  obtain ⟨_,l,u,_⟩ := stable start (by decide) (by decide)
  apply nz (start+83) (by decide)
  refine finalZero (fun n => (state n).value) l u ?_
  intro t ht
  have lo : 770 ≤ start+t := by unfold start; omega
  have hi : start+t < 700000442 := by unfold start; omega
  exact (update _ lo hi (stable _ lo hi.le) (nz _ (by omega))).2
