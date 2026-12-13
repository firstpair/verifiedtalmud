import VerifiedTalmud.Catalog

namespace Talmud.KinshipExtensionReading
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:9:12.
MODELING: Zeira takes the wording beyond parents and children. Test sufficiency of the stated relationship for exclusion from the witness role. -/

def basic (directKin : Prop) (excluded : Prop) := directKin → excluded

def extensionRule (p : Person) (directKin : Prop) (otherKin : Prop) (excluded : Prop) := p=«rav-zera» ∧ (directKin ∨ otherKin → excluded)

theorem necessaryAddition (directKin : Prop) (otherKin : Prop) (excluded : Prop) : basic directKin excluded ∧ ¬extensionRule «rav-zera» directKin otherKin excluded ↔ otherKin ∧ ¬directKin ∧ ¬excluded := by
  unfold basic extensionRule at *
  grind

theorem separateBranch (directKin : Prop) (otherKin : Prop) (excluded : Prop) : basic directKin excluded → (extensionRule «rav-zera» directKin otherKin excluded ↔ (otherKin → excluded)) := by
  unfold basic extensionRule at *
  grind

end Talmud.KinshipExtensionReading
