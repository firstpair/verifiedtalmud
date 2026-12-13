import VerifiedTalmud.Catalog

namespace Talmud.AlleySeizure
open Catalog
set_option autoImplicit false

def acquires (p : Person) (a : Prop) := p=«rav» ∧ ¬a ∨ p=«rabbi-yochanan-b-napacha»

theorem district (a : Prop) : acquires «rabbi-yochanan-b-napacha» a ∧ ¬acquires «rav» a ↔ a := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold acquires at *
  grind

theorem stable (p : Person) : acquires p True ∧ acquires p False ↔ p=«rabbi-yochanan-b-napacha» := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold acquires at *
  grind

end Talmud.AlleySeizure
