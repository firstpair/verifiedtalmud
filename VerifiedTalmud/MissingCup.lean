import VerifiedTalmud.Catalog

namespace Talmud.MissingCup
open Catalog

/- SOURCE: Temurah 22b:11–13.
MODELING: Limit Rabbi's alternate dilemma to the remainder view. Compare the rival readings of whether both cups must remain present. Leave the outcome unresolved. -/

def narrow (both : Prop) (remainder : Prop) := remainder ↔ both

def broad (remainder : Prop) := remainder

theorem presentPair (both : Prop) (remainder : Prop) : (narrow both remainder ↔ broad remainder) ↔ both := by
  unfold narrow broad at *
  grind

theorem missingWitness (both : Prop) (remainder : Prop) : ¬remainder → (narrow both remainder ∧ ¬broad remainder ↔ ¬both) := by
  unfold narrow broad at *
  grind

end Talmud.MissingCup
