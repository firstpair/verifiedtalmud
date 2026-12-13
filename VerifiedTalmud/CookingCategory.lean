import VerifiedTalmud.Catalog

namespace Talmud.CookingCategory
open Catalog
set_option autoImplicit false

def cooking (p : Person) (e f l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l ↔ ¬e) ∨ p=«rabbi-shimon-b-lakish» ∧ (l ↔ ¬(e ∧ f))

theorem split (e f : Prop) : (cooking «rabbi-yochanan-b-napacha» e f False ∧ cooking «rabbi-shimon-b-lakish» e f True) ↔ e ∧ ¬f := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold cooking at *
  grind

theorem inclusion (e f a b : Prop) (x : cooking «rabbi-yochanan-b-napacha» e f a) (y : cooking «rabbi-shimon-b-lakish» e f b) : (a → b) ∧ (f → (a ↔ b)) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold cooking at *
  grind

end Talmud.CookingCategory
