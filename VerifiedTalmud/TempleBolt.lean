import VerifiedTalmud.Catalog

namespace Talmud.TempleBolt
open Catalog
set_option autoImplicit false

def bolt (p : Person) (t d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (t ∨ d)

theorem newCases (t d : Prop) : (bolt «rabbi-yehudah-b-ilai» t d ∧ ¬(t ∧ d)) ↔ (t ↔ ¬d) := by
  unfold bolt at *
  grind

theorem relative (t d : Prop) (x : ¬bolt «rabbi-yehudah-b-ilai» t d) : bolt «rabbi-yehudah-b-ilai» (¬t) d ∧ bolt «rabbi-yehudah-b-ilai» t (¬d) ∧ ¬(t ∧ d) := by
  unfold bolt at *
  grind

end Talmud.TempleBolt
