import VerifiedTalmud.Catalog

namespace Talmud.ServiceDecree
open Catalog
set_option autoImplicit false

def compare (p : Person) (w d : Prop) := p=«rav-ashi» ∧ ((d ↔ w))

theorem evidence (w d : Prop) (x : compare «rav-ashi» w d) : (¬d ↔ ¬w) ∧ ¬compare «rav-ashi» (¬w) d := by
  unfold compare at *
  grind

theorem distinguish (d k : Prop) (x : compare «rav-ashi» True d) (y : compare «rav-ashi» False k) : ¬(d ↔ k) ∧ ¬(d → k) := by
  unfold compare at *
  grind

end Talmud.ServiceDecree
