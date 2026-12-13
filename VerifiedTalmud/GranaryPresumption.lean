import VerifiedTalmud.Catalog

namespace Talmud.GranaryPresumption
open Catalog
set_option autoImplicit false

def locations (p : Person) (c f h : Prop) := p=«rebbi-abba-mari» ∧ ((c → f) ∧ (f → ¬h))

theorem conflict (c f h : Prop) (x : locations «rebbi-abba-mari» c f h) : (h → ¬c) ∧ (c → ¬h) := by
  unfold locations at *
  grind

theorem limits (c f h : Prop) (x : locations «rebbi-abba-mari» c f h) : (¬f → ¬c) ∧ locations «rebbi-abba-mari» False True False := by
  unfold locations at *
  grind

end Talmud.GranaryPresumption
