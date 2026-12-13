import VerifiedTalmud.Catalog

namespace Talmud.MaturityWindows
open Catalog
set_option autoImplicit false

def held (p : Person) (a b x : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (a<x ∧ x<b)

theorem between (a b x y : Nat) (h : x<y) (k : held «rabbi-yehoshua-b-levi» a b x) : ¬held «rabbi-yehoshua-b-levi» a b y ↔ b≤y := by
  unfold held at *
  grind

theorem both (a b x y z : Nat) (h : held «rabbi-yehoshua-b-levi» a b x) (k : held «rabbi-yehoshua-b-levi» a b z) (f : x<y) (g : y<z) : held «rabbi-yehoshua-b-levi» a b y ∧ z-x<b-a := by
  unfold held at *
  grind

end Talmud.MaturityWindows
