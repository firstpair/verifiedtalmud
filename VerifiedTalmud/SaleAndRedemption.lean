import VerifiedTalmud.Catalog

namespace Talmud.SaleAndRedemption
open Catalog
set_option autoImplicit false

def distinction (p : Person) (t r s : Prop) := p=«rava» ∧ (¬r ∧ (s ↔ ¬t))

theorem identify (t r s : Prop) (x : distinction «rava» t r s) : (¬r ∧ ¬s ↔ t) ∧ (s → ¬r) := by
  unfold distinction at *
  grind

theorem difference : distinction «rava» True False False ∧ distinction «rava» False False True ∧ ¬distinction «rava» False True True := by
  unfold distinction at *
  grind

end Talmud.SaleAndRedemption
