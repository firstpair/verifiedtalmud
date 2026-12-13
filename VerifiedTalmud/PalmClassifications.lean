import VerifiedTalmud.Catalog

namespace Talmud.PalmClassifications
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (f b t : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((¬f → b) ∧ (f → ¬t))

theorem independent (f : Prop) : ¬exceptional «rabbi-yehudah-b-ilai» f f f := by
  unfold exceptional at *
  by_cases hf : f <;> simp [hf]

theorem diagnosis (b t : Prop) : (exceptional «rabbi-yehudah-b-ilai» False b t ∧ exceptional «rabbi-yehudah-b-ilai» True b t) ↔ b ∧ ¬t := by
  unfold exceptional at *
  grind

end Talmud.PalmClassifications
