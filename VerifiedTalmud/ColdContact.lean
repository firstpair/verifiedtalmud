import VerifiedTalmud.Catalog

namespace Talmud.ColdContact
open Catalog
set_option autoImplicit false

def contact (p : Person) (c r k : Prop) := p=«abaye» ∧ ((c → r) ∧ ¬k)

theorem rinse (c r k : Prop) (x : contact «abaye» c r k) (y : c) : r ∧ ¬k := by
  unfold contact at *
  grind

theorem prevent (c r k : Prop) (x : contact «abaye» c r k) (y : ¬r) : ¬c ∧ ¬k := by
  unfold contact at *
  grind

end Talmud.ColdContact
