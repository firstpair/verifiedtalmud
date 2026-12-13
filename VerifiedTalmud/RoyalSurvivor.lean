import VerifiedTalmud.Catalog

namespace Talmud.RoyalSurvivor
open Catalog
set_option autoImplicit false

def survive (p : Person) (a d : Prop) := p=«rav» ∧ (¬a → ¬d)

theorem remnant (a d : Prop) (x : survive «rav» a d) (y : d) : a ∧ ¬survive «rav» False d := by
  unfold survive at *
  grind

theorem converse (a : Prop) : (survive «rav» a True ∧ survive «rav» a False) ↔ a := by
  unfold survive at *
  grind

end Talmud.RoyalSurvivor
