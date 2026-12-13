import VerifiedTalmud.Catalog

namespace Talmud.ExileOffsets
open Catalog
set_option autoImplicit false

def dates (p : Person) (r g s d : Nat) := p=«rabbi-yishmael-b-yose» ∧ (r+180=d ∧ g+80=d ∧ s+40=d)

theorem intervals (r g s d : Nat) (h : dates «rabbi-yishmael-b-yose» r g s d) : g=r+100 ∧ s=g+40 ∧ g<s := by
  unfold dates at *
  grind

theorem midpoint (r g s d : Nat) (h : dates «rabbi-yishmael-b-yose» r g s d) : s+s=g+d ∧ d=r+140+40 := by
  unfold dates at *
  grind

end Talmud.ExileOffsets
