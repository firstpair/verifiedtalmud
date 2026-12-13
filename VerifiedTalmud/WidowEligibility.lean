import VerifiedTalmud.Catalog

namespace Talmud.WidowEligibility
open Catalog
set_option autoImplicit false

def paired (p : Person) (d w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((d → w) ∧ (¬d → ¬w))

theorem inverse (d w : Prop) (h : paired «rabbi-yehudah-b-ilai» d w) : (w ↔ d) ∧ (¬w ↔ ¬d) := by
  unfold paired at *
  grind

theorem two (a b c d : Prop) (x : paired «rabbi-yehudah-b-ilai» a b) (y : paired «rabbi-yehudah-b-ilai» c d) : (b ∧ ¬d) ↔ a ∧ ¬c := by
  unfold paired at *
  grind

end Talmud.WidowEligibility
