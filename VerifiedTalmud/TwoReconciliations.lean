import VerifiedTalmud.Catalog

namespace Talmud.TwoReconciliations
open Catalog

/- SOURCE: Bekhorot 32a:4–6.
MODELING: One reconciliation distinguishes size classes, another supposes two large cases under different local practice. The text leaves which teacher said which unspecified. -/

def size (smallOne : Prop) (smallTwo : Prop) := ¬(smallOne ↔ smallTwo)

def place (smallOne : Prop) (smallTwo : Prop) (samePlace : Prop) := ¬smallOne ∧ ¬smallTwo ∧ ¬samePlace

theorem incompatibleReconstructions (smallOne : Prop) (smallTwo : Prop) (samePlace : Prop) : place smallOne smallTwo samePlace → ¬size smallOne smallTwo := by
  unfold size place at *
  grind

theorem equalCases (smallOne : Prop) (smallTwo : Prop) (samePlace : Prop) : (smallOne ↔ smallTwo) → ((size smallOne smallTwo ∨ place smallOne smallTwo samePlace) ↔ ¬smallOne ∧ ¬samePlace) := by
  unfold size place at *
  grind

end Talmud.TwoReconciliations
