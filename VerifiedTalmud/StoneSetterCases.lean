import VerifiedTalmud.Catalog

namespace Talmud.StoneSetterCases
open Catalog
set_option autoImplicit false

def construction (p : Person) (m t y r : Prop) := p=«rabbi-yose-b-chalafta» ∧ (y ∧ (r ↔ m ∨ t))

theorem division (m t y r : Prop) (h : construction «rabbi-yose-b-chalafta» m t y r) : (y≠r ↔ ¬m ∧ ¬t) := by
  unfold construction at *
  grind

theorem test (m t y r : Prop) (h : construction «rabbi-yose-b-chalafta» m t y r) (k : ¬m) : (r ↔ t) ∧ (r → y) := by
  unfold construction at *
  grind

end Talmud.StoneSetterCases
