import VerifiedTalmud.Catalog

namespace Talmud.FloorCenter
open Catalog
set_option autoImplicit false

def joined (p : Person) (t c : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬t ∨ c)

theorem restriction (c : Prop) : (joined «rabbi-yehudah-b-ilai» False c ∧ ¬joined «rabbi-yehudah-b-ilai» True c) ↔ ¬c := by
  unfold joined at *
  grind

theorem inverse (t : Prop) : (joined «rabbi-yehudah-b-ilai» t True ∧ ¬joined «rabbi-yehudah-b-ilai» t False) ↔ t := by
  unfold joined at *
  grind

end Talmud.FloorCenter
