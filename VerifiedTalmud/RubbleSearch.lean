import VerifiedTalmud.Catalog

namespace Talmud.RubbleSearch
open Catalog
set_option autoImplicit false

def rescue (p : Person) (u d c : Prop) := p=«rabbi-mattia-b-heresh» ∧ ((u → c) ∧ (d → ¬c))

theorem incompatible (u d c : Prop) (h : rescue «rabbi-mattia-b-heresh» u d c) : ¬(u ∧ d) ∧ (¬c → ¬u) := by
  unfold rescue at *
  grind

theorem revision (u d : Prop) (h : rescue «rabbi-mattia-b-heresh» u d True) (a : u) : ¬d ∧ ¬rescue «rabbi-mattia-b-heresh» u True False := by
  unfold rescue at *
  grind

end Talmud.RubbleSearch
