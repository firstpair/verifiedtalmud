import VerifiedTalmud.Catalog

namespace Talmud.ConditionalValuation
open Catalog

/- SOURCE: Shevuot 11a:8–9.
MODELING: Rabba’s reply distinguishes needed offerings from conditional valuation for another purpose. A suitable animal valued for its own kind regains intrinsic sanctity in the objection. -/

def conditionalValuation (p : Person) (needed : Prop) (sameKind : Prop) := p=«rabbah-b-nachmani» ∧ (needed ∨ (¬needed ∧ sameKind))

theorem criterion (needed : Prop) (sameKind : Prop) : ¬conditionalValuation «rabbah-b-nachmani» needed sameKind ↔ ¬needed ∧ ¬sameKind := by
  unfold conditionalValuation at *
  grind

theorem consequence (needed : Prop) : conditionalValuation «rabbah-b-nachmani» needed True ∧ ¬conditionalValuation «rabbah-b-nachmani» needed False ↔ ¬needed := by
  unfold conditionalValuation at *
  grind

end Talmud.ConditionalValuation
