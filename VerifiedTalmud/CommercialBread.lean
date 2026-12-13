import VerifiedTalmud.Catalog

namespace Talmud.CommercialBread
open Catalog
set_option autoImplicit false

def bread (p : Person) (n s : Prop) := p=«rabbi-yaakov-b-acha» ∧ (n ∧ s)

theorem narrow (n s : Prop) : (n ∧ ¬bread «rabbi-yaakov-b-acha» n s) ↔ n ∧ ¬s := by
  unfold bread at *
  grind

theorem diagnose (n s : Prop) (h : ¬bread «rabbi-yaakov-b-acha» n s) : (s → ¬n) ∧ (n → ¬s) ∧ ¬bread «rabbi-yaakov-b-acha» False s := by
  unfold bread at *
  grind

end Talmud.CommercialBread
