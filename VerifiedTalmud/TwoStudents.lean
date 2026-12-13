import VerifiedTalmud.Catalog

namespace Talmud.TwoStudents
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:6:1–2.
MODELING: Treat Zeira’s three transmissions on daytime work as unconditional prohibition, permission, or local custom. A custom-sensitive reading follows the local rule and otherwise the fixed verdict applies. Do not assign a transmission to an individual student. -/

def observed (p : Person) (custom fixedYes localYes : Prop) :=
 p=«rav-zera» ∧ ((custom ∧ localYes) ∨ (¬custom ∧ fixedYes))

theorem regional (c a : Prop) : observed «rav-zera» c a True ∧ ¬observed «rav-zera» c a False ↔ c := by
  unfold observed at *
  grind

theorem ambiguous (a b localYes : Prop) : (observed «rav-zera» True a localYes ↔ observed «rav-zera» False b localYes) ↔ (localYes ↔ b) := by
  unfold observed at *
  grind

theorem complete (c a d b : Prop) (u : observed «rav-zera» c a True ↔ observed «rav-zera» d b True) (v : observed «rav-zera» c a False ↔ observed «rav-zera» d b False) (l : Prop) : observed «rav-zera» c a l ↔ observed «rav-zera» d b l := by
  unfold observed at *
  grind

end Talmud.TwoStudents
