import VerifiedTalmud.Catalog

namespace Talmud.BreadAndParchedGrain
open Catalog

/- SOURCE: Jerusalem Talmud Challah 1:1:7–8.
MODELING: Compare Zeira's alignment of parched grain with bread of its kind against the actual-bread test raised in the exchange. Assume the two candidate triggers independently for this comparison. -/

def species (p : Person) (breadKind : Prop) (parched : Prop) := p=«rav-zera» ∧ (parched ↔ breadKind)

def actual (actualBread : Prop) (parched : Prop) := parched ↔ actualBread

theorem exactDispute (breadKind : Prop) (actualBread : Prop) (parched : Prop) : (actualBread → breadKind) → (¬(species «rav-zera» breadKind parched ↔ actual actualBread parched) ↔ breadKind ∧ ¬actualBread) := by
  unfold species actual at *
  grind

theorem inferringTheBroaderReading (breadKind : Prop) (actualBread : Prop) (parched : Prop) : species «rav-zera» breadKind parched → parched → ¬actualBread → breadKind ∧ ¬actual actualBread parched := by
  unfold species actual at *
  grind

end Talmud.BreadAndParchedGrain
