import OMAStatements.S_arxiv_2611_22959
open OMA.S_arxiv_2611_22959

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22959.main := by
  intro G _ C z h hz hh
  have noL (a b c : G) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
      (e : h*b=a) : h*c ≠ z := by
    intro he
    apply hz a ha b hb c hc
    calc
      z = h*c := he.symm
      _ = (h*b)*b⁻¹*c := by group
      _ = a*b⁻¹*c := by rw [e]
  have noLinv (a b c : G) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
      (e : h*b=a) : h*z ≠ c := by
    intro he
    apply hz b hb a ha c hc
    calc
      z = h⁻¹*c := by rw [← he]; group
      _ = b*(h*b)⁻¹*c := by group
      _ = b*a⁻¹*c := by rw [e]
  have noR (a b c : G) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
      (e : b*h=a) : c*h ≠ z := by
    intro he
    apply hz c hc b hb a ha
    calc
      z = c*h := he.symm
      _ = c*b⁻¹*(b*h) := by group
      _ = c*b⁻¹*a := by rw [e]
  have noRinv (a b c : G) (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
      (e : b*h=a) : z*h ≠ c := by
    intro he
    apply hz c hc a ha b hb
    calc
      z = c*h⁻¹ := by rw [← he]; group
      _ = c*(b*h)⁻¹*b := by group
      _ = c*a⁻¹*b := by rw [e]
  constructor
  · rintro ⟨u, b, hb, eb, hu⟩ t
    constructor
    · rintro ⟨c, hc, ec, ht⟩
      rcases hc with hc | rfl <;> rcases ht with ht | ht
      · exact ⟨c, hc, ec, ht⟩
      · have : h*c = z := ec.trans ht
        exact False.elim (noL u b c hu hb hc eb this)
      · exact False.elim (noLinv u b t hu hb ht eb ec)
      · have : h = 1 := by
          have e : h*c=c := ec.trans ht
          calc
            h = (h*c)*c⁻¹ := by group
            _ = c*c⁻¹ := by rw [e]
            _ = 1 := by group
        exact False.elim (hh this)
    · rintro ⟨c,hc,ec,ht⟩
      exact ⟨c, Or.inl hc, ec, Or.inl ht⟩
  constructor
  · intro he t ht
    rcases ht with ⟨c,hc,ec,ht⟩
    rcases hc with hc | hc <;> rcases ht with ht | ht
    · exact False.elim (he ⟨t,c,hc,ec,ht⟩)
    · exact Or.inl ht
    · subst c; exact Or.inr ec.symm
    · exact Or.inl ht
  constructor
  · rintro ⟨u, b, hb, eb, hu⟩ t
    constructor
    · rintro ⟨c, hc, ec, ht⟩
      rcases hc with hc | rfl <;> rcases ht with ht | ht
      · exact ⟨c, hc, ec, ht⟩
      · have : c*h = z := ec.trans ht
        exact False.elim (noR u b c hu hb hc eb this)
      · exact False.elim (noRinv u b t hu hb ht eb ec)
      · have : h = 1 := by
          have e : c*h=c := ec.trans ht
          calc
            h = c⁻¹*(c*h) := by group
            _ = c⁻¹*c := by rw [e]
            _ = 1 := by group
        exact False.elim (hh this)
    · rintro ⟨c,hc,ec,ht⟩
      exact ⟨c, Or.inl hc, ec, Or.inl ht⟩
  · intro he t ht
    rcases ht with ⟨c,hc,ec,ht⟩
    rcases hc with hc | hc <;> rcases ht with ht | ht
    · exact False.elim (he ⟨t,c,hc,ec,ht⟩)
    · exact Or.inl ht
    · subst c; exact Or.inr ec.symm
    · exact Or.inl ht