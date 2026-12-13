import VerifiedTalmud.Catalog

namespace Talmud.YearlyRemainders
open Catalog
set_option autoImplicit false

def advance (o l w : Nat) := ((4*o+5*l) % 7=w)

theorem exchange (o l w : Nat) (h : advance (o+1) l w) : advance o (l+1) ((w+1) % 7) := by
  unfold advance at *
  grind

theorem cycle (o l w : Nat) (h : advance o l w) : advance (o+1) (l+2) w := by
  unfold advance at *
  grind

end Talmud.YearlyRemainders
