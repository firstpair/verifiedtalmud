import VerifiedTalmud.Catalog

namespace Talmud.GuestPortions
open Catalog
set_option autoImplicit false

def account (a b c r : Nat) := (a≤1 ∧ b≤1 ∧ c≤1 ∧ a+b+c+r=3)

theorem allThree (a b c r : Nat) (x : account a b c r) (h : r=0) : a=1 ∧ b=1 ∧ c=1 := by
  unfold account at *
  grind

theorem remaining (a b c r : Nat) (x : account a b c r) (h : r=1) : (a=0 ↔ b=1 ∧ c=1) ∧ a+b+c=2 := by
  unfold account at *
  grind

end Talmud.GuestPortions
