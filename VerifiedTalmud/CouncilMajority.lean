import VerifiedTalmud.Catalog
/-! Berakhot 62b:13. Rabbi Elazar’s interpretation compares
Avishai son of Zeruiah to a majority of the Sanhedrin. Model the lower
bound for an odd-sized body, not a literal valuation of a person. -/
namespace Talmud.CouncilMajority
open Catalog

def comparison : List String := ["אבישי", "בן", "צרויה", "ששקול", "כרובה", "של", "סנהדרין:"]

def weight (p : Person) (body votes : Nat) := p = «avishai» ∧ body < 2 * votes
def son (p q : Person) := p = «avishai» ∧ q = «zeruiah»
theorem least (n v : Nat) : weight «avishai» (2*n+1) v ↔ n+1 ≤ v := by
  simp [weight]
  omega
theorem seventyOne (v : Nat) : weight «avishai» 71 v ↔ 36 ≤ v := least 35 v
theorem only (p : Person) (n v : Nat) (h : weight p (2*n+1) v) :
    son p «zeruiah» ∧ n < v := by
  rcases h with ⟨rfl,h⟩
  exact ⟨⟨rfl,rfl⟩,by omega⟩
theorem boundary (n v : Nat) :
    weight «avishai» (2*n+1) (v+1) ∧ ¬weight «avishai» (2*n+1) v ↔ v=n := by
  simp only [least]
  omega

end Talmud.CouncilMajority
