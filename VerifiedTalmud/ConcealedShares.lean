import VerifiedTalmud.Catalog

namespace Talmud.ConcealedShares
open Catalog
set_option autoImplicit false

def divide (c : Prop) (w h : Nat) := ((c ∧ w=2*h) ∨ (¬c ∧ h=2*w))

theorem switch (c : Prop) (w h : Nat) (x : divide c w h) : divide (¬c) h w ∧ (w=h ↔ w+h=0) := by
  unfold divide at *
  grind

theorem fixed (c : Prop) (w h a b : Nat) (x : divide c w h) (y : divide c a b) (k : w+h=a+b) : w=a ∧ h=b := by
  unfold divide at *
  grind

end Talmud.ConcealedShares
