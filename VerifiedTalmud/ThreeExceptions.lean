import VerifiedTalmud.Catalog

namespace Talmud.ThreeExceptions
open Catalog
set_option autoImplicit false

def defaultRule (p : Person) (g s l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬g ∧ ¬s ∧ ¬l

theorem exception (g s l : Prop) : ¬defaultRule «rabbi-yochanan-b-napacha» g s l ↔ g ∨ s ∨ l := by
  unfold defaultRule at *
  grind

theorem outside (g s l a : Prop) (x : defaultRule «rabbi-yochanan-b-napacha» g s l) : defaultRule «rabbi-yochanan-b-napacha» (g ∨ a) s l ↔ ¬a := by
  unfold defaultRule at *
  grind

end Talmud.ThreeExceptions
