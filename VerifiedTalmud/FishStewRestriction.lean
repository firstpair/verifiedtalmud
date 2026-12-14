import VerifiedTalmud.Catalog

namespace Talmud.FishStewRestriction
open Catalog
set_option autoImplicit false

def excluded (p : Person) (c k u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((u ↔ c ∨ k))

theorem stew_only (c k u : Prop) (x : excluded «rabbi-yochanan-b-napacha» c k u) (y : ¬k) : (u ↔ c) ∧ ¬(excluded «rabbi-yochanan-b-napacha» (¬c) k u) := by
  unfold excluded at *
  grind

theorem compare (c k u : Prop) (x : excluded «rabbi-yochanan-b-napacha» c k u) (w : Prop) : (¬(u ↔ w)) ↔ ((c ∨ k) ∧ ¬w) ∨ (w ∧ ¬c ∧ ¬k) := by
  unfold excluded at *
  grind

end Talmud.FishStewRestriction
