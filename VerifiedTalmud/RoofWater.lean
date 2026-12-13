import VerifiedTalmud.Catalog

namespace Talmud.RoofWater
open Catalog
set_option autoImplicit false

def rights (p : Person) (d r : Prop) := p= «rav-nachman-b-yaakov» ∧ (d → r) ∨ p=«rav-yosef-b-chiyya» ∧ (d ↔ r)

theorem gap (d p : Prop) : (rights «rav-nachman-b-yaakov» d p ∧ ¬rights «rav-yosef-b-chiyya» d p) ↔ p ∧ ¬d := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-yosef-b-chiyya» := by decide
  unfold rights at *
  grind

theorem onlyDrip (d p : Prop) (x : rights «rav-yosef-b-chiyya» d p) : rights «rav-nachman-b-yaakov» d p ∧ (¬d ↔ ¬p) := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-yosef-b-chiyya» := by decide
  unfold rights at *
  grind

end Talmud.RoofWater
