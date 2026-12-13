import VerifiedTalmud.Catalog

namespace Talmud.ObliqueMention
open Catalog
set_option autoImplicit false

def indirect (p : Person) (n d : Prop) := p=«bar-hovez» ∧ (¬n ∧ d)

theorem explicitOnly (n d : Prop) (h : indirect «bar-hovez» n d) : ¬(d → n) ∧ ¬(d ↔ n) := by
  unfold indirect at *
  grind

theorem broaden (n d : Prop) (r : Prop) (h : indirect «bar-hovez» n d) : (d → n ∨ r) ↔ r := by
  unfold indirect at *
  grind

end Talmud.ObliqueMention
