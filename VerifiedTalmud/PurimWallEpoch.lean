import VerifiedTalmud.Catalog

namespace Talmud.PurimWallEpoch
open Catalog
set_option autoImplicit false

def day (p : Person) (w : Prop) (d : Nat) := p=«rabbi-yehoshua-b-korha» ∧ ((w ∧ d=15) ∨ (¬w ∧ d=14))

theorem recover (w z : Prop) (d e : Nat) (h : day «rabbi-yehoshua-b-korha» w d) (k : day «rabbi-yehoshua-b-korha» z e) : (d=e ↔ (w ↔ z)) := by
  unfold day at *
  grind

theorem later (w z : Prop) (d e : Nat) (h : day «rabbi-yehoshua-b-korha» w d) (k : day «rabbi-yehoshua-b-korha» z e) : (e>d ↔ ¬w ∧ z ∧ e=d+1) := by
  unfold day at *
  grind

end Talmud.PurimWallEpoch
