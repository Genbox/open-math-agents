import OMAStatements.S_oeis_a289035

-- Keep the merged disproof's tree representation, with one letter per leaf.
-- A pending letter is enough at a boundary, even with an arbitrary suffix.
namespace WordCert
open OMA.S_oeis_a289035

inductive T where
  | nil
  | bit (x : Bool)
  | cat (a b : T)

open T

def flat : T → List Bool
  | nil => []
  | bit b => [b]
  | cat a b => flat a ++ flat b

def size : T → ℕ
  | nil => 0
  | bit _ => 1
  | cat a b => size a + size b

def close : Option Bool → T
  | none => nil
  | some b => bit b

def read : T → Option Bool → T × Option Bool
  | nil, c => (nil,c)
  | bit b, none => (nil,some b)
  | bit true, some true => (bit true,some true)
  | bit false, some false => (cat (bit false) (cat (bit false) (cat (bit true) (bit false))),none)
  | bit _, some _ => (cat (bit false) (cat (bit true) (bit false)),none)
  | cat a b, c =>
    let x := read a c
    let y := read b x.2
    (cat x.1 y.1, y.2)

lemma spec (t : T) (c : Option Bool) (r : List Bool) :
    flat (read t c).1 ++ step (flat (close (read t c).2) ++ r) =
      step (flat (close c) ++ (flat t ++ r)) := by
  induction t generalizing c r with
  | nil => rfl
  | bit x => rcases c with _ | _ | _ <;> cases x <;> rfl
  | cat a b ha hb =>
    simp only [read, flat, List.append_assoc, hb, ha]

def tree : ℕ → T
  | 0 => cat (bit false) (bit false)
  | i+1 => let z := read (tree i) none; cat z.1 (close z.2)

lemma correct (i : ℕ) : flat (tree i) = w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := spec (tree i) none []
    have endbit (c) : step (flat (close c)) = flat (close c) := by
      rcases c with _ | _ | _ <;> rfl
    simp only [List.append_nil, endbit, ih] at e
    exact e

lemma length (t : T) : (flat t).length = size t := by
  induction t <;> simp_all [flat, size]

set_option maxHeartbeats 8000000 in
lemma count : size (tree 22) = 268184 := by decide +kernel

lemma expected : A289004 22 = 268182 := by decide +kernel

end WordCert

open WordCert OMA.S_oeis_a289035 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289035.main) := by
  intro h
  have e := h.1 22
  rw [← correct, length, count, expected] at e
  exact absurd e (by decide +kernel)
