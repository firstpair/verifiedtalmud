import VerifiedTalmud.Catalog

namespace Talmud.ElderHorse
open Catalog
set_option autoImplicit false

def contrast (p : Person) (w g r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r ↔ w) ∧ g)

theorem conflict (w g r : Prop) (x : contrast «rabbi-yochanan-b-napacha» w g r) (j : w) : ¬(g → ¬r) ∧ ¬(r → ¬g) := by
  unfold contrast at *
  grind

theorem scope (w g r : Prop) (x : contrast «rabbi-yochanan-b-napacha» w g r) : ((w ∧ ¬g) ↔ r) ↔ ¬w := by
  unfold contrast at *
  grind

end Talmud.ElderHorse
