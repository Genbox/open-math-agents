import OMAStatements.S_arxiv_2611_34245

open OMA.S_arxiv_2611_34245

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34245.main := by
  intro n A B X Y hA hB
  obtain ⟨hAXA, hXAX, hAX⟩ := hA
  obtain ⟨hBYB, _, hBY⟩ := hB
  let Q := A * X
  let P := B * Y
  change ((Q * P = Q ∧ P * Q = Q) ↔ SpaceLE A B) ∧
    (SpaceLE A B ↔ A = P * A * P) ∧
    (SquareLE A B ↔ SpaceLE A B ∧ A = Q * B * Q) ∧
    (SquareLE A B ↔ SpaceLE A B ∧ ∃ E : Matrix (Fin n) (Fin n) ℂ, E * E = E ∧ A = E * B * E) ∧
    (SquareLE A B ↔ SpaceLE A B ∧ X = X * B * X)
  have hQA : Q * A = A := hAXA
  have hAQ : A * Q = A := by dsimp [Q]; rw [hAX, ← mul_assoc, hAXA]
  have hQX : Q * X = X := by
    change A * X * X = X
    rw [hAX, hXAX]
  have hXQ : X * Q = X := by dsimp [Q]; rw [← mul_assoc, hXAX]
  have hQQ : Q * Q = Q := by
    change Q * (A * X) = A * X
    rw [← mul_assoc, hQA]
  have hPB : P * B = B := hBYB
  have hBP : B * P = B := by dsimp [P]; rw [hBY, ← mul_assoc, hBYB]
  have hPP : P * P = P := by
    change P * (B * Y) = B * Y
    rw [← mul_assoc, hPB]
  have spaceSupports : SpaceLE A B ↔ P * A = A ∧ A * P = A := by
    constructor
    · rintro ⟨u, v, hl, hr⟩
      exact ⟨by rw [hl, ← mul_assoc, hPB], by rw [hr, mul_assoc, hBP]⟩
    · rintro ⟨hl, hr⟩
      refine ⟨Y * A, A * Y, ?_, ?_⟩
      · simpa [P, mul_assoc] using hl.symm
      · simpa [P, hBY.symm, mul_assoc] using hr.symm
  have compress : SpaceLE A B ↔ A = P * A * P := by
    rw [spaceSupports]
    constructor
    · rintro ⟨hl, hr⟩
      rw [hl, hr]
    · intro h
      constructor
      · calc
          P * A = P * (P * A * P) := congrArg (P * ·) h
          _ = P * A * P := by rw [← mul_assoc P (P * A) P, ← mul_assoc P P A, hPP]
          _ = A := h.symm
      · calc
          A * P = (P * A * P) * P := congrArg (· * P) h
          _ = P * A * P := by rw [mul_assoc (P * A), hPP]
          _ = A := h.symm
  have projectors : (Q * P = Q ∧ P * Q = Q) ↔ SpaceLE A B := by
    rw [spaceSupports]
    constructor
    · rintro ⟨hQP, hPQ⟩
      constructor
      · calc
          P * A = P * (Q * A) := by rw [hQA]
          _ = A := by rw [← mul_assoc, hPQ, hQA]
      · calc
          A * P = A * Q * P := by rw [hAQ]
          _ = A := by rw [mul_assoc, hQP, hAQ]
    · rintro ⟨hPA, hAP⟩
      constructor
      · calc
          Q * P = X * (A * P) := by
            change (A * X) * P = X * (A * P)
            rw [hAX, mul_assoc]
          _ = Q := by rw [hAP, ← hAX]
      · change P * (A * X) = A * X
        rw [← mul_assoc, hPA]
  have cubed : A ^ 3 = A * B * A ↔ A = Q * B * Q := by
    constructor
    · intro h
      calc
        A = Q * A * Q := by rw [hQA, hAQ]
        _ = X * A ^ 3 * X := by
          change A * X * A * (A * X) = X * A ^ 3 * X
          nth_rw 1 [hAX]
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = X * (A * B * A) * X := by rw [h]
        _ = Q * B * Q := by
          nth_rw 1 [show Q = X * A from hAX]
          dsimp [Q]
          simp only [mul_assoc]
    · intro h
      calc
        A ^ 3 = A * A * A := by simp only [pow_succ, pow_zero, one_mul]
        _ = A * (Q * B * Q) * A := congrArg (fun z => A * z * A) h
        _ = (A * Q) * B * (Q * A) := by simp only [mul_assoc]
        _ = A * B * A := by rw [hAQ, hQA]
  refine ⟨projectors, compress, ?_, ?_, ?_⟩
  · exact and_congr_right fun _ => cubed
  · constructor
    · rintro ⟨hspace, h⟩
      exact ⟨hspace, Q, hQQ, cubed.mp h⟩
    · rintro ⟨hspace, E, hEE, hE⟩
      have hEA : E * A = A := calc
        E * A = E * (E * B * E) := congrArg (E * ·) hE
        _ = E * B * E := by rw [← mul_assoc E (E * B) E, ← mul_assoc E E B, hEE]
        _ = A := hE.symm
      have hAE : A * E = A := calc
        A * E = (E * B * E) * E := congrArg (· * E) hE
        _ = E * B * E := by rw [mul_assoc (E * B), hEE]
        _ = A := hE.symm
      refine ⟨hspace, ?_⟩
      calc
        A ^ 3 = A * A * A := by simp only [pow_succ, pow_zero, one_mul]
        _ = A * (E * B * E) * A := congrArg (fun z => A * z * A) hE
        _ = (A * E) * B * (E * A) := by simp only [mul_assoc]
        _ = A * B * A := by rw [hAE, hEA]
  · refine and_congr_right fun _ => cubed.trans ?_
    constructor
    · intro h
      calc
        X = X * A * X := hXAX.symm
        _ = X * (Q * B * Q) * X := congrArg (fun z => X * z * X) h
        _ = X * Q * B * (Q * X) := by simp only [mul_assoc]
        _ = X * B * X := by rw [hXQ, hQX]
    · intro h
      calc
        A = A * X * A := hAXA.symm
        _ = A * (X * B * X) * A := congrArg (fun z => A * z * A) h
        _ = Q * B * Q := by
          nth_rw 2 [show Q = X * A from hAX]
          dsimp [Q]
          simp only [mul_assoc]