import VerifiedTalmud.Catalog

namespace Talmud.PraiseDissent
open Catalog
set_option autoImplicit false

def praise (p : Person) (d r u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (d ∧ ¬r ∧ (u → r))

theorem inference (d r u : Prop) (h : praise «rabbi-yochanan-b-napacha» d r u) : ¬u ∧ ¬(d → r) := by
  unfold praise at *
  grind

theorem separate (d r : Prop) : (praise «rabbi-yochanan-b-napacha» d r False ↔ d ∧ ¬r) ∧ ¬praise «rabbi-yochanan-b-napacha» d r True := by
  unfold praise at *
  grind

end Talmud.PraiseDissent
