import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1
/-!
# Five labels on one matching

Credit: @Genbox

Orient the complementary cycles by p. The incoming edge at v receives
two labels S v. At v these, the outgoing labels S (p v), and the
single label c v on the matching edge must partition the five labels.
The matching itself supplies the sixth colour.

For a label present on a cycle, an odd distance to its next occurrence
forces that label on the incoming edge. The distance is zero at a mark.
The alternating phase is only required on cycles with a missing label.
The second step fills the remaining slots on those cycles.
-/
namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1_H2_R1
open SimpleGraph Finset BergeFulkersonConjecture
open scoped Classical
variable {V : Type}

/-- Find a matching whose five labels obey the gap and capacity conditions. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 (Fin n) → Fin 3,
      ∀ v : Fin n, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    (¬ ∃ φ : Sym2 (Fin n) → Sym2 PetersenVertex, ∀ v : Fin n, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    ∃ (m : Fin n → Fin n) (p : Equiv.Perm (Fin n)) (c : Fin n → Fin 5) (phase : Fin n → Bool),
      Function.Involutive m ∧
      (∀ v w, G.Adj v w ↔ w = m v ∨ w = p v ∨ v = p w) ∧
      (∀ v, m v ≠ p v ∧ v ≠ p (m v) ∧ v ≠ p (p v)) ∧
      (∀ v, c (m v) = c v) ∧
    let R := fun (v : Fin n) (i : Fin 5) (k : ℕ) =>
      c (p^[k] v) = i ∧ ∀ j < k, c (p^[j] v) ≠ i
    (∀ v, ∃ k, Even k ∧ R (p v) (c v) k) ∧
    (∀ v, (∃ i : Fin 5, ∀ k, c (p^[k] v) ≠ i) → phase (p v) ≠ phase v) ∧
    (∀ v, (univ.filter (fun i : Fin 5 => ∃ k, Odd k ∧ R v i k)).card ≤ 2)

/-- Complete the prescribed matching labels along the cycles. -/
def H2 : Prop :=
  ∀ {V : Type} (p : Equiv.Perm V) (c : V → Fin 5) (phase : V → Bool),
    let R := fun (v : V) (i : Fin 5) (k : ℕ) =>
      c (p^[k] v) = i ∧ ∀ j < k, c (p^[j] v) ≠ i
    (∀ v, ∃ k, Even k ∧ R (p v) (c v) k) →
    (∀ v, (∃ i : Fin 5, ∀ k, c (p^[k] v) ≠ i) → phase (p v) ≠ phase v) →
    (∀ v, (univ.filter (fun i : Fin 5 => ∃ k, Odd k ∧ R v i k)).card ≤ 2) →
    ∃ S : V → Finset (Fin 5), (∀ v, (S v).card = 2) ∧ (∀ v, c v ∉ S v) ∧
      ∀ v i, i ∈ S (p v) ↔ i ≠ c v ∧ i ∉ S v

lemma assemble (G : SimpleGraph V) (m : V → V) (p : Equiv.Perm V)
    (inv : Function.Involutive m)
    (edges : ∀ v w, G.Adj v w ↔ w = m v ∨ w = p v ∨ v = p w)
    (sep : ∀ v, m v ≠ p v ∧ v ≠ p (m v) ∧ v ≠ p (p v))
    (c : V → Fin 5) (hc : ∀ v, c (m v) = c v)
    (S : V → Finset (Fin 5)) (size : ∀ v, (S v).card = 2)
    (off : ∀ v, c v ∉ S v)
    (toggle : ∀ v i, i ∈ S (p v) ↔ i ≠ c v ∧ i ∉ S v) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  let L (v w : V) : Finset (Fin 5) :=
    if w = m v then {c v} else if w = p v then S w else S v
  have lm (v : V) : L v (m v) = {c v} := if_pos rfl
  have lp (v : V) : L v (p v) = S (p v) := by simp [L,(sep v).1.symm]
  have lr (v : V) : L (p v) v = S (p v) := by
    have hh : v ≠ m (p v) := by
      intro he
      exact (sep v).1 (by simpa only [inv (p v)] using congrArg m he)
    simp [L,hh,(sep v).2.2]
  have sym (v w : V) (h : G.Adj v w) : L w v = L v w := by
    rcases (edges v w).mp h with rfl|rfl|rfl
    · have h' := lm (m v)
      rw [inv v,hc] at h'
      rw [h',lm]
    · rw [lp,lr]
    · rw [lr,lp]
  let F (i : Fin 5) : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => G.Adj v w ∧ i ∈ L v w
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun v w h => ⟨h.1.symm, by rw [sym v w h.1];exact h.2⟩⟩ }
  let P : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => w = m v
      adj_sub := fun {v w} h => (edges v w).mpr (Or.inl h)
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun v w h => by rw [h,inv v]⟩ }
  have pf : P.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    exact fun v => ⟨m v,rfl,fun _ h => h⟩
  have ff (i : Fin 5) : (F i).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    have prev (w : V) (h : v = p w) : L v w = S v := by rw [h,lr]
    have mem (w : V) : (F i).Adj v w ↔
        (w = m v ∧ i = c v) ∨ (w = p v ∧ i ≠ c v ∧ i ∉ S v) ∨ (v = p w ∧ i ∈ S v) := by
      change G.Adj v w ∧ i ∈ L v w ↔ _
      rw [edges]
      by_cases hm : w = m v
      · subst w
        simp [lm,(sep v).1,(sep v).2.1]
      by_cases hp : w = p v
      · subst w
        simp [hm,lp,toggle,(sep v).2.2]
      by_cases hw : v = p w
      · rw [prev w hw]; tauto
      · simp [hm,hp,hw]
    simp_rw [mem]
    by_cases he : i = c v
    · simp [he,off]
    by_cases hs : i ∈ S v
    · refine ⟨p.symm v, by simp [he,hs], ?_⟩
      intro w hw
      have hw' : v = p w := by simpa [he,hs] using hw
      rw [hw',p.symm_apply_apply]
    · simp [he,hs]
  let M : Fin 6 → G.Subgraph := Fin.snoc F P
  refine ⟨M,?_,?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hh : M (Fin.last 5) = P := Fin.snoc_last (α := fun _ : Fin 6 => G.Subgraph) (x := P) (p := F)
      rw [hh];exact pf
    · simpa [M] using ff i
  · rintro ⟨v,w⟩ he
    change G.Adj v w at he
    rw [card_filter,Fin.sum_univ_castSucc]
    simp only [M, Fin.snoc_castSucc, Fin.snoc_last]
    have eq : (∑ i, if s(v,w) ∈ (F i).edgeSet then 1 else 0 : ℕ) = (L v w).card := by
      rw [← card_filter]
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and,Subgraph.mem_edgeSet]
      exact ⟨fun h => h.2, fun h => ⟨he,h⟩⟩
    have ep : s(v,w) ∈ P.edgeSet ↔ w = m v := Iff.rfl
    rw [eq, if_congr ep rfl rfl]
    rcases (edges v w).mp he with hm|hp|hw
    · subst w; simp [lm]
    · subst w; simp [lp,size,(sep v).1.symm]
    · have hne : w ≠ m v := fun e => (sep v).2.1 (by rwa [← e])
      rw [if_neg hne,hw,lr,size]

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1.H2 := by
  intro mark complete n hn he G _ hconn hc hb h3 hp
  obtain ⟨m,p,c,phase,inv,edges,sep,eq,gap,alt,cap⟩ :=
    mark n hn he G hconn hc hb h3 hp
  obtain ⟨S,hs,ho,ht⟩ := complete p c phase gap alt cap
  exact assemble G m p inv edges sep c eq S hs ho ht

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1_H2_R1
