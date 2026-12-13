import VerifiedTalmud.Catalog

namespace Talmud.DistantLion
open Catalog
set_option autoImplicit false

def approach (p : Person) (a b : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (a=400 ∧ b=300)

theorem fraction (a b : Nat) (h : approach «rabbi-yehoshua-b-hananyah» a b) : 4*b=3*a ∧ a-b<b := by
  unfold approach at *
  grind

theorem retreat (a b : Nat) (h : approach «rabbi-yehoshua-b-hananyah» a b) (d : Nat) (j : b+d≥a) : d≥100 ∧ (d=100 ↔ b+d=a) := by
  unfold approach at *
  grind

end Talmud.DistantLion
