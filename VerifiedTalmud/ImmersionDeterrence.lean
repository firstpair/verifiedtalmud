import VerifiedTalmud.Catalog

namespace Talmud.ImmersionDeterrence
open Catalog
set_option autoImplicit false

def shortfall (n a : Nat) := (n<40 ∧ 40≤n+a)

theorem least (n a : Nat) : shortfall n a ↔ n<40 ∧ 40-n≤a := by
  unfold shortfall at *
  grind

theorem sensitive (n a : Nat) (x : 0<a) (y : shortfall n a) : ¬shortfall n (a-1) ↔ n+a=40 := by
  unfold shortfall at *
  grind

end Talmud.ImmersionDeterrence
