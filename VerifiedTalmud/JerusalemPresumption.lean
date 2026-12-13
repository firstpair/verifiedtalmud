import VerifiedTalmud.Catalog

namespace Talmud.JerusalemPresumption
open Catalog
set_option autoImplicit false

def knowledge (p : Person) (w k : Prop) := p=«rabbi-elazar-b-pedat» ∧ (w → k)

theorem qualified (w : Prop) : knowledge «rabbi-elazar-b-pedat» w True ∧ knowledge «rabbi-elazar-b-pedat» w False ↔ ¬w := by
  unfold knowledge at *
  grind

theorem contrast (w k : Prop) (x : knowledge «rabbi-elazar-b-pedat» w k) (a : ¬k) : ¬w ∧ knowledge «rabbi-elazar-b-pedat» False True := by
  unfold knowledge at *
  grind

end Talmud.JerusalemPresumption
