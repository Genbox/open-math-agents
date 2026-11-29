import OMAStatements.S_mse_823134

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := by
  intro B h
  classical
  by_contra hc
  have hlocal (d : Fin (B+1)) :
      ∃ N : ℕ, ∀ p ≥ N, ¬(0 < d.val ∧ Even d.val ∧ p.Prime ∧ (p+d.val).Prime) := by
    by_contra! h'
    obtain ⟨p,_,hpos,hev,_,_⟩ := h' 0
    apply hc
    refine ⟨d.val,hpos,by omega,hev,?_⟩
    intro N
    obtain ⟨p,hp,_,_,hp',hq'⟩ := h' N
    exact ⟨p,hp,hp',hq'⟩
  choose lim hlim using hlocal
  obtain ⟨p,q,hp,hpq,hgap,pp,pq⟩ := h ((∑ d,lim d)+3)
  let d : Fin (B+1) := ⟨q-p,by omega⟩
  have hsum : lim d ≤ ∑ i, lim i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
  apply hlim d p (by omega)
  change 0 < q-p ∧ Even (q-p) ∧ p.Prime ∧ (p+(q-p)).Prime
  have e : p+(q-p)=q := by omega
  rw [e]
  refine ⟨by omega,?_,pp,pq⟩
  obtain ⟨a,ha⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := pq.odd_of_ne_two (by omega)
  exact ⟨b-a,by omega⟩