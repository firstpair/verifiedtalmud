import VerifiedTalmud.Catalog

namespace Talmud.GardenPattern
open Catalog
set_option autoImplicit false

def beds (p : Person) (d r : Prop) := p=«rav-yosef-b-chiyya» ∧ (d → r)

theorem ambiguity (r : Prop) : (beds «rav-yosef-b-chiyya» True r ∧ beds «rav-yosef-b-chiyya» False r) ↔ r := by
  unfold beds at *
  grind

theorem bridge (d : Prop) (r a : Prop) (x : beds «rav-yosef-b-chiyya» d r) (b : r → d ∨ a) (y : ¬a) : (r ↔ d) ∧ (¬d → ¬r) ∧ (beds «rav-yosef-b-chiyya» d False ↔ ¬d) := by
  unfold beds at *
  grind

end Talmud.GardenPattern
