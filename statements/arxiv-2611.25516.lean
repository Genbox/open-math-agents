import Mathlib

/-!
# A six-term Prouhet–Tarry–Escott construction
Ryutaro Misawa, Masanori Sawa and Filip Špiranec, Lemma B.1: the two
specified sign sets are disjoint two-element sets with zero coordinate sums.
Under the stated relations among hᵢ, aᵢ, bᵢ, the two resulting multisets of
six rationals have equal power sums through degree five. Lists retain
multiplicities; λ witnesses the proportionality condition in (B.2).

Source: https://arxiv.org/abs/2611.25516, Lemma B.1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_25516

def S₁ : Finset (ℚ × ℚ) := {(1,1),(-1,-1)}
def S₂ : Finset (ℚ × ℚ) := {(1,-1),(-1,1)}

def leftTerms (h₁ h₂ h₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℚ) : List ℚ :=
  [h₁+a₁+b₁,h₁-a₁-b₁,h₂+a₂+b₂,h₂-a₂-b₂,h₃+a₃+b₃,h₃-a₃-b₃]
def rightTerms (h₁ h₂ h₃ a₁ a₂ a₃ b₁ b₂ b₃ : ℚ) : List ℚ :=
  [h₁+a₁-b₁,h₁-a₁+b₁,h₂+a₂-b₂,h₂-a₂+b₂,h₃+a₃-b₃,h₃-a₃+b₃]

theorem main : Disjoint S₁ S₂ ∧ S₁.card=2 ∧ S₂.card=2 ∧
    (∑ z ∈ S₁, z.1)=0 ∧ (∑ z ∈ S₁, z.2)=0 ∧
    (∑ z ∈ S₂, z.1)=0 ∧ (∑ z ∈ S₂, z.2)=0 ∧
    ∀ h₁ h₂ h₃ a₁ a₂ a₃ b₁ b₂ b₃ l : ℚ,
      h₁+h₂+h₃=0 → a₁*b₁=l*(h₂-h₃) → a₂*b₂=l*(h₃-h₁) →
      a₃*b₃=l*(h₁-h₂) →
      3*h₂^2+a₂^2+b₂^2=3*h₁^2+a₁^2+b₁^2 →
      3*h₃^2+a₃^2+b₃^2=3*h₁^2+a₁^2+b₁^2 →
      (leftTerms h₁ h₂ h₃ a₁ a₂ a₃ b₁ b₂ b₃).length = 6 ∧
      (rightTerms h₁ h₂ h₃ a₁ a₂ a₃ b₁ b₂ b₃).length = 6 ∧
      ∀ k : Fin 6,
        ((leftTerms h₁ h₂ h₃ a₁ a₂ a₃ b₁ b₂ b₃).map fun x => x^k.val).sum =
        ((rightTerms h₁ h₂ h₃ a₁ a₂ a₃ b₁ b₂ b₃).map fun x => x^k.val).sum := by sorry

end OMA.S_arxiv_2611_25516