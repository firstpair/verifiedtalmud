import VerifiedTalmud.Catalog

namespace Talmud.MixedOilUsage
open Catalog
set_option autoImplicit false

def forbidden (a _b : Nat) := (0<a)

theorem minority (a b : Nat) (x : 0<a) (y : a<b) : forbidden a b ∧ forbidden b a ∧ 2*a<a+b := by
  unfold forbidden at *
  grind

theorem growth (a b k : Nat) (x : forbidden a b) : forbidden a (b+k) ∧ (¬forbidden (b+k) a ↔ b=0 ∧ k=0) := by
  unfold forbidden at *
  grind

end Talmud.MixedOilUsage
