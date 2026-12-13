import VerifiedTalmud.Catalog

namespace Talmud.ProphecyHearing
open Catalog
set_option autoImplicit false

def compatible (p : Person) (d k m : Prop) := p=«moses» ∧ ((d ∨ m) ∧ (d → ¬k))

theorem report (d k m : Prop) (x : compatible «moses» d k m) (v : k) : ¬d ∧ m := by
  unfold compatible at *
  grind

theorem partialReport (d k m : Prop) (x : compatible «moses» d k m) (v : ¬m) : d ∧ ¬k := by
  unfold compatible at *
  grind

end Talmud.ProphecyHearing
