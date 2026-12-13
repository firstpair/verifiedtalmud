import VerifiedTalmud.Catalog

namespace Talmud.OverlappingLip
open Catalog

/- SOURCE: Bekhorot 40a:21.
MODELING: Pappa rejects requiring the two described features together. Model this particular blemish alone. -/

def strictTest (overlap : Prop) (pointed : Prop) := overlap ∧ pointed

def pappa (p : Person) (overlap : Prop) := p=«rav-pappa» ∧ overlap

theorem extraCases (overlap : Prop) (pointed : Prop) : pappa «rav-pappa» overlap ∧ ¬strictTest overlap pointed ↔ overlap ∧ ¬pointed := by
  unfold strictTest pappa at *
  grind

theorem changingShape (overlap : Prop) : ¬(strictTest overlap True ↔ strictTest overlap False) ↔ pappa «rav-pappa» overlap := by
  unfold strictTest pappa at *
  grind

end Talmud.OverlappingLip
