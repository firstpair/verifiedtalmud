import VerifiedTalmud.Catalog

namespace Talmud.OathGrounds
open Catalog
set_option autoImplicit false

/- Test just the stated grounds for exemption, not complete rulings. -/
def ground (p : Person) (act certain : Prop) :=
  (p = «rabbi-yochanan-b-napacha» ∧ ¬act) ∨
  (p = «rabbi-shimon-b-lakish» ∧ ¬certain)

theorem distinguish (a c : Prop) :
    (ground «rabbi-yochanan-b-napacha» a c ↔ ground «rabbi-shimon-b-lakish» a c)
    ↔ (a ↔ c) := by
  have h : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold ground
  grind

theorem loaf_and_variants :
    (∀ p, p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish» → ground p False False) ∧
    ¬ground «rabbi-yochanan-b-napacha» True False ∧
    ¬ground «rabbi-shimon-b-lakish» False True := by
  have h : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold ground
  grind

end Talmud.OathGrounds
