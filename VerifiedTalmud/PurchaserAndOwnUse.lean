import VerifiedTalmud.Catalog

namespace Talmud.PurchaserAndOwnUse
open Catalog
set_option autoImplicit false

def application (p : Person) (s b : Prop) := p=«rava» ∧ ((b → ¬s) ∧ s)

theorem buyer (s b : Prop) (x : b) : ¬application «rava» s b ∧ ¬application «rava» True b := by
  unfold application at *
  grind

theorem scope (s b : Prop) : (application «rava» s b ↔ s ∧ ¬b) ∧ (¬b → (application «rava» s b ↔ s)) := by
  unfold application at *
  grind

end Talmud.PurchaserAndOwnUse
