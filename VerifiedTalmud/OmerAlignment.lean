import VerifiedTalmud.Catalog

namespace Talmud.OmerAlignment
open Catalog
set_option autoImplicit false

def festival (s f : Nat) := (f=s+49)

theorem week (s f : Nat) (h : festival s f) : f % 7=s % 7 ∧ f+1=s+50 := by
  unfold festival at *
  grind

theorem shift (s f t g : Nat) (x : festival s f) (y : festival t g) (z : t=s+1) : g=f+1 ∧ g % 7≠f % 7 := by
  unfold festival at *
  grind

end Talmud.OmerAlignment
