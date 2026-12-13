import VerifiedTalmud.Catalog

namespace Talmud.HeavenlyWindows
open Catalog
set_option autoImplicit false

def windows (e w m : Nat) := (e=w ∧ m=1 ∧ e+w+m=365)

theorem balance (e w m : Nat) (x : windows e w m) : e=182 ∧ w=182 ∧ e+w=364 := by
  unfold windows at *
  grind

theorem parity (e w m : Nat) (x : windows e w m) : ¬∃ a : Nat, a+a=e+w+m := by
  unfold windows at *
  grind

end Talmud.HeavenlyWindows
