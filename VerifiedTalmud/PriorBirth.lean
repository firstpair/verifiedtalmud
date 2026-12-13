import VerifiedTalmud.Catalog

namespace Talmud.PriorBirth
open Catalog

/- SOURCE: Bekhorot 20a:4–5.
MODELING: Use Akiva’s information-based classification. Assume the alternatives concerning prior birth are exhaustive and the evidence is consistent. -/

def uncertain (p : Person) (priorPossible firstPossible : Prop) := p=Person.akiva ∧ priorPossible ∧ firstPossible

theorem unique (a b : Prop) (h : a ∨ b) : ¬uncertain Person.akiva a b ↔ ¬(a ↔ b) := by
  unfold uncertain at *
  grind

theorem combine (a b c d : Prop) : uncertain Person.akiva (a ∧ c) (b ∧ d) ↔ uncertain Person.akiva a b ∧ uncertain Person.akiva c d := by
  unfold uncertain at *
  grind

end Talmud.PriorBirth
