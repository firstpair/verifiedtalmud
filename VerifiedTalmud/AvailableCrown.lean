import VerifiedTalmud.Catalog

namespace Talmud.AvailableCrown
open Catalog
set_option autoImplicit false

def inferior (p : Person) (a r k : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r → a) ∧ (k → ¬a))

theorem rebuttal (a r k : Prop) (x : inferior «rabbi-yochanan-b-napacha» a r k) (h : r) : a ∧ ¬k := by
  unfold inferior at *
  grind

theorem vacant (a r : Prop) : (inferior «rabbi-yochanan-b-napacha» a r True ∧ ¬r) ↔ ¬a ∧ ¬r := by
  unfold inferior at *
  grind

end Talmud.AvailableCrown
