import VerifiedTalmud.Catalog

namespace Talmud.PublicWells
open Catalog
set_option autoImplicit false

def boards (p : Person) (w u b : Prop) := p=«rabbi-yehudah-b-bava» ∧ ((b ↔ w ∧ u))

theorem well (w u b : Prop) (x : boards «rabbi-yehudah-b-bava» w u b) (h : w ∨ u) : (¬b ↔ ¬(w ↔ u)) := by
  unfold boards at *
  grind

theorem both (w u : Prop) : (boards «rabbi-yehudah-b-bava» w u False ∧ boards «rabbi-yehudah-b-bava» (¬w) (¬u) True) ↔ ¬w ∧ ¬u := by
  unfold boards at *
  grind

end Talmud.PublicWells
