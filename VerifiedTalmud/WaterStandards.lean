import VerifiedTalmud.Catalog

namespace Talmud.WaterStandards
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 8:1:14.
MODELING: Eleazar distinguishes two thresholds for water. No numerical ordering is given. Use the same volume units. -/

def enough (p : Person) (amount : Nat) (salve : Nat) (mortar : Nat) (dew : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((dew ∧ salve≤amount) ∨ (¬dew ∧ mortar≤amount))

theorem orderingEvidence (amount : Nat) (salve : Nat) (mortar : Nat) : enough «rabbi-elazar-b-pedat» amount salve mortar True → ¬enough «rabbi-elazar-b-pedat» amount salve mortar False → salve<mortar := by
  unfold enough at *
  grind

theorem commonRange (amount : Nat) (salve : Nat) (mortar : Nat) : enough «rabbi-elazar-b-pedat» amount salve mortar True ∧ enough «rabbi-elazar-b-pedat» amount salve mortar False ↔ max salve mortar≤amount := by
  unfold enough at *
  grind

end Talmud.WaterStandards
