import VerifiedTalmud.Catalog

namespace Talmud.BasketSanctity
open Catalog
set_option autoImplicit false

def inclusion (p : Person) (t r f : Prop) := p=«rebbi-jacob-b-hama» ∧ ((t ∧ r → f))

theorem needed (t r : Prop) : ¬inclusion «rebbi-jacob-b-hama» t r False ↔ t ∧ r := by
  unfold inclusion at *
  grind

theorem alternatives : inclusion «rebbi-jacob-b-hama» True False False ∧ inclusion «rebbi-jacob-b-hama» False True False := by
  unfold inclusion at *
  grind

end Talmud.BasketSanctity
