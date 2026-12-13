import VerifiedTalmud.Catalog

namespace Talmud.HouseAndBed
open Catalog
set_option autoImplicit false

def transfers (p : Person) (g s : Prop) := p=«rabbi-meir» ∧ g ∧ s

theorem parallel (g s : Prop) (h : g ∨ s) : ¬transfers «rabbi-meir» g s ↔ (g ↔ ¬s) := by
  unfold transfers at *
  grind

theorem extension (g s : Prop) : g ∧ ¬transfers «rabbi-meir» g s ↔ g ∧ ¬s := by
  unfold transfers at *
  grind

end Talmud.HouseAndBed
