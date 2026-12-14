import VerifiedTalmud.Catalog

namespace Talmud.ProhibitionSets
open Catalog

/- SOURCE: Sanhedrin 57b:20.
MODELING: Take firstClass as the court category in the first clause and secondClass as the Noahide prohibition. The Sages point to cases in the latter outside the former. -/

def equivalent (p : Person) (firstClass : Prop) (secondClass : Prop) := p=«rabbi-meir» ∧ (firstClass ↔ secondClass)

def extra (firstClass : Prop) (secondClass : Prop) := secondClass ∧ ¬firstClass

theorem refutingDirection (firstClass : Prop) (secondClass : Prop) : extra firstClass secondClass → ¬equivalent «rabbi-meir» firstClass secondClass ∧ (firstClass → secondClass) := by
  unfold equivalent extra at *
  grind

theorem distinguishingEvidence (firstClass : Prop) (secondClass : Prop) : (firstClass → secondClass) → (¬equivalent «rabbi-meir» firstClass secondClass ↔ extra firstClass secondClass) := by
  unfold equivalent extra at *
  grind

end Talmud.ProhibitionSets
