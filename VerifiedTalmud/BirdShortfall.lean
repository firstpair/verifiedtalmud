import VerifiedTalmud.Catalog

namespace Talmud.BirdShortfall
open Catalog
set_option autoImplicit false

def repair (a b k : Nat) := (3≤a+k ∧ 1≤b)

theorem shortfall (a b k : Nat) (x : a+b=4) (y : 1≤b) : repair a b k ↔ b≤1+k := by
  unfold repair at *
  grind

theorem evenSplit (k : Nat) : repair 2 2 k ↔ 1≤k := by
  unfold repair at *
  grind

def guarantee (p : Person) (u o : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ((u ↔ o))

theorem splitPlacement (u : Prop) : (guarantee «rabbi-yehoshua-b-hananyah» u False ∨ guarantee «rabbi-yehoshua-b-hananyah» u True) ∧ ¬(guarantee «rabbi-yehoshua-b-hananyah» u False ∧ guarantee «rabbi-yehoshua-b-hananyah» u True) := by
  unfold guarantee at *
  grind

theorem unknown (u : Prop) : ¬(∀ o : Prop, guarantee «rabbi-yehoshua-b-hananyah» u o) := by
  intro h
  have a := h True
  have b := h False
  unfold guarantee at *
  grind

end Talmud.BirdShortfall
