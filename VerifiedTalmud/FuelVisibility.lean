import VerifiedTalmud.Catalog

namespace Talmud.FuelVisibility
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (f v c : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((f → v ∨ c))

theorem gap (v c : Prop) : (¬exceptional «rabbi-yehudah-b-ilai» True v c ∧ exceptional «rabbi-yehudah-b-ilai» False v c) ↔ ¬v ∧ ¬c := by
  unfold exceptional at *
  grind

theorem insufficient (v c : Prop) (x : v ∨ c) : exceptional «rabbi-yehudah-b-ilai» True v c ∧ exceptional «rabbi-yehudah-b-ilai» False v c ∧ ¬exceptional «rabbi-yehudah-b-ilai» True False False := by
  unfold exceptional at *
  grind

end Talmud.FuelVisibility
