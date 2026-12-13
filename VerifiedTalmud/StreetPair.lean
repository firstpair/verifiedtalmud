import VerifiedTalmud.Catalog

namespace Talmud.StreetPair
open Catalog
set_option autoImplicit false

def street (p : Person) (a b c d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (a ∧ b ∨ c ∧ d)

theorem mixed (a d : Prop) : (¬street «rabbi-yehudah-b-ilai» a False False d ∧ street «rabbi-yehudah-b-ilai» a False True d) ↔ d := by
  unfold street at *
  grind

theorem robust (a b c d : Prop) : (street «rabbi-yehudah-b-ilai» False b c d ∧ street «rabbi-yehudah-b-ilai» a b False d) ↔ a ∧ b ∧ c ∧ d := by
  unfold street at *
  grind

end Talmud.StreetPair
