import VerifiedTalmud.Catalog

namespace Talmud.LambsAndBreadOrder
open Catalog
set_option autoImplicit false

def interpret (p : Person) (t b u : Prop) := p=«rabbi-yose-b-hameshullam» ∧ ((¬t → b) ∧ (t → ¬u) ∧ ¬b)

theorem exclusion (t b u : Prop) (h : interpret «rabbi-yose-b-hameshullam» t b u) : t ∧ ¬u := by
  unfold interpret at *
  grind

theorem conflict (t b u : Prop) (h : interpret «rabbi-yose-b-hameshullam» t b u) (a : Prop) (k : a → b) : ¬a ∧ ¬u := by
  unfold interpret at *
  grind

end Talmud.LambsAndBreadOrder
