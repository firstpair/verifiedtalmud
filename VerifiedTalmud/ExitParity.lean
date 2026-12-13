import VerifiedTalmud.Catalog

namespace Talmud.ExitParity
open Catalog
set_option autoImplicit false

def parity (p : Person) (u d : Prop) := p=«abaye» ∧ (u → ¬d)

theorem ordinary (u d : Prop) (x : parity «abaye» u d) (a : u) : ¬d ∧ ¬parity «abaye» u True := by
  unfold parity at *
  grind

theorem split (u : Prop) : (parity «abaye» u True ↔ parity «abaye» u False) ↔ ¬u := by
  unfold parity at *
  grind

end Talmud.ExitParity
