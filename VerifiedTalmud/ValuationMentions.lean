import VerifiedTalmud.Catalog

namespace Talmud.ValuationMentions
open Catalog

/- SOURCE: Sanhedrin 14b:11–13.
MODELING: Reconstruct Rav Pappa's challenge to a uniform reading of priest mentions. The movable and land paragraphs supply three and four new mentions. Prior counts occurrences before both. -/

def target (p : Person) (movable : Nat) (land : Nat) := p=«rav-pappa» ∧ movable=3 ∧ land=9+1

def cumulative (movable : Nat) (land : Nat) (prior : Nat) := movable=prior+3 ∧ land=prior+3+4

theorem noUniformCount (movable : Nat) (land : Nat) (prior : Nat) : target «rav-pappa» movable land → ¬cumulative movable land prior ∧ land≠4 := by
  unfold target cumulative at *
  grind

theorem lowerBoundOnMismatch (movable : Nat) (land : Nat) (prior : Nat) : cumulative movable land prior → land=10 → prior=3 ∧ movable=2*3 ∧ ¬target «rav-pappa» movable land := by
  unfold target cumulative at *
  grind

end Talmud.ValuationMentions
