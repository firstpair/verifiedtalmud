import VerifiedTalmud.Catalog

namespace Talmud.LastAcceleration
open Catalog
set_option autoImplicit false

def last (i n t a : Nat) := (i=n ∧ a<t)

theorem unique (i j n t a : Nat) (x : last i n t a) (y : last j n t a) : i=j ∧ 0<t-a := by
  unfold last at *
  grind

theorem noChange (i n t a : Nat) (h : i≤n) : ¬ last i n t a ↔ i<n ∨ t≤a := by
  unfold last at *
  grind

end Talmud.LastAcceleration
