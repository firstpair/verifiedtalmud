import VerifiedTalmud.Catalog

namespace Talmud.TorahLocation
open Catalog

/- SOURCE: Nedarim 14b:2–3.
MODELING: Nahman distinguishes holding the scroll from leaving it on the ground. Test reference to its sacred contents either by explicit wording or by holding it. -/

def torahLocation (p : Person) (held : Prop) (explicitWords : Prop) := p=«rav-nachman-b-yaakov» ∧ (held ∨ explicitWords)

theorem criterion (explicitWords : Prop) : torahLocation «rav-nachman-b-yaakov» True explicitWords ∧ ¬torahLocation «rav-nachman-b-yaakov» False explicitWords ↔ ¬explicitWords := by
  unfold torahLocation at *
  grind

theorem consequence (held : Prop) : torahLocation «rav-nachman-b-yaakov» held True ∧ ¬torahLocation «rav-nachman-b-yaakov» held False ↔ ¬held := by
  unfold torahLocation at *
  grind

end Talmud.TorahLocation
