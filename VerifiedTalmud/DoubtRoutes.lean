import VerifiedTalmud.Catalog

namespace Talmud.DoubtRoutes
open Catalog
set_option autoImplicit false

def routes (p : Person) (d f h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → f) ∧ (h → f))

theorem combine (d f h : Prop) (x : routes «rabbi-yochanan-b-napacha» d f h) (q : ¬f) : ¬d ∧ ¬h := by
  unfold routes at *
  grind

theorem reverse (d f : Prop) : (routes «rabbi-yochanan-b-napacha» d f True ∧ ¬d) ↔ f ∧ ¬d := by
  unfold routes at *
  grind

end Talmud.DoubtRoutes
