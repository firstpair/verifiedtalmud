import VerifiedTalmud.Catalog

namespace Talmud.ReturnedBelt
open Catalog

/- SOURCE: Kiddushin 13a:4–8.
MODELING: Restrict Nahman’s reconstruction to return of property with no explicit refusal. Distinguish agreement expressed at transfer and prior arrangement from assent only afterward. -/

def supported (p : Person) (atTransfer arranged yes : Prop) := p=«rav-nachman-b-yaakov» ∧ atTransfer ∧ (arranged ∨ yes)

theorem gap (t y : Prop) : supported «rav-nachman-b-yaakov» t True y ∧ ¬supported «rav-nachman-b-yaakov» t False y ↔ t ∧ ¬y := by
  unfold supported at *
  grind

theorem late (a y : Prop) : ¬supported «rav-nachman-b-yaakov» False a y := by
  unfold supported at *
  grind

end Talmud.ReturnedBelt
