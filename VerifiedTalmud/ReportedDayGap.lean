import VerifiedTalmud.Catalog

namespace Talmud.ReportedDayGap
open Catalog

/- SOURCE: Niddah 25b:8–10.
MODELING: Track only the argument from Shmuel's reported forty-one days versus forty counted from immersion. On a common counting convention encode an earlier origin by a nonnegative offset. The alternative convention is a sensitivity test, not a competing textual report or a medical claim. -/

def report (p : Person) (sinceImmersion : Nat) (reportedAge : Nat) := p=«shmuel-(amora)» ∧ sinceImmersion=40 ∧ reportedAge=41

def offset (sinceImmersion : Nat) (reportedAge : Nat) (gap : Nat) := reportedAge=sinceImmersion+gap

theorem sameConvention (sinceImmersion : Nat) (reportedAge : Nat) (gap : Nat) : report «shmuel-(amora)» sinceImmersion reportedAge → (offset sinceImmersion reportedAge gap ↔ gap=1) := by
  unfold report offset at *
  grind

theorem dependenceOnCounting (sinceImmersion : Nat) (reportedAge : Nat) (gap : Nat) : report «shmuel-(amora)» sinceImmersion reportedAge → (reportedAge=sinceImmersion+gap+1 ↔ gap=0) := by
  unfold report at *
  grind

end Talmud.ReportedDayGap
