import VerifiedTalmud.Catalog

namespace Talmud.FirstOfferingFate
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:16.
MODELING: For a surviving first offering distinguish Yohanan’s displacement from Zeira’s narrower condition for immediate disposition. No claim of final law. -/

def setAside (p : Person) (present : Prop) := p=«rabbi-yochanan-b-napacha» ∧ present

def immediate (p : Person) (present : Prop) (animalFit : Prop) (bloodFit : Prop) := p=«rav-zera» ∧ present ∧ ¬animalFit ∧ ¬bloodFit

theorem remainingQuestion (present : Prop) (animalFit : Prop) (bloodFit : Prop) : setAside «rabbi-yochanan-b-napacha» present → (¬immediate «rav-zera» present animalFit bloodFit ↔ animalFit ∨ bloodFit) := by
  unfold setAside immediate at *
  grind

theorem oneRouteEnough (present : Prop) (bloodFit : Prop) : present → bloodFit → setAside «rabbi-yochanan-b-napacha» present ∧ ¬immediate «rav-zera» present False bloodFit := by
  unfold setAside immediate at *
  grind

end Talmud.FirstOfferingFate
