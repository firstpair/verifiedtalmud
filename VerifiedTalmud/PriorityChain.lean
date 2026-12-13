import VerifiedTalmud.Catalog

namespace Talmud.PriorityChain
open Catalog
set_option autoImplicit false

def objection (p : Person) (a s c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∧ s ∧ ¬c)

theorem transitive (a s c : Prop) (x : objection «rabbi-yochanan-b-napacha» a s c) : ¬(a → s → c) := by
  unfold objection at *
  grind

theorem ranking (a s c : Prop) (x : objection «rabbi-yochanan-b-napacha» a s c) (i j k : Nat) (u : a ↔ i>j) (v : s ↔ j>k) : ¬(c ↔ i>k) := by
  unfold objection at *
  grind

end Talmud.PriorityChain
