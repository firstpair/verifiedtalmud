import VerifiedTalmud.Catalog

namespace Talmud.LivestockCustom
open Catalog
set_option autoImplicit false

def sale (p : Person) (s l d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((s ∧ l) ∨ (¬s ∧ d))

theorem locality (s d : Prop) : (sale «rabbi-yehudah-b-ilai» s True d ∧ ¬sale «rabbi-yehudah-b-ilai» s False d) ↔ s := by
  unfold sale at *
  grind

theorem damage (s l : Prop) : (sale «rabbi-yehudah-b-ilai» s l True ∧ ¬sale «rabbi-yehudah-b-ilai» s l False) ↔ ¬s := by
  unfold sale at *
  grind

end Talmud.LivestockCustom
