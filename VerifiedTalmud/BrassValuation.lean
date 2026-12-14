import VerifiedTalmud.Catalog

namespace Talmud.BrassValuation
open Catalog
set_option autoImplicit false

def prices (g a b : Nat) := (a=2*g ∧ 2*b=2*g)

theorem gap (g a b : Nat) (x : prices g a b) : a=2*b ∧ a-b=g := by
  unfold prices at *
  grind

theorem pair (g a b : Nat) (x : prices g a b) : 2*a=4*g ∧ (2*a=2*b ↔ g=0) := by
  unfold prices at *
  grind

end Talmud.BrassValuation
