import VerifiedTalmud.Catalog

namespace Talmud.MixedMustard
open Catalog
set_option autoImplicit false

def method (p : Person) (v : Prop) := p=«rav» ∧ v ∨ p=«shmuel-(amora)» ∧ ¬v ∨ p=«rabbi-yochanan-b-napacha»

theorem opposition (v : Prop) : (method «rav» v ↔ ¬method «shmuel-(amora)» v) ∧ method «rabbi-yochanan-b-napacha» v := by
  have a : «rav» ≠ «shmuel-(amora)» := by decide
  have b : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  have c : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold method
  grind

theorem both (p : Person) : method p True ∧ method p False ↔ p=«rabbi-yochanan-b-napacha» := by
  have a : «rav» ≠ «shmuel-(amora)» := by decide
  unfold method
  grind

end Talmud.MixedMustard
