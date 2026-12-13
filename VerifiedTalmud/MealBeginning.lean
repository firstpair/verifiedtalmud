import VerifiedTalmud.Catalog

namespace Talmud.MealBeginning
open Catalog
set_option autoImplicit false

def beginning (p : Person) (w b : Prop) := p=«rav» ∧ w ∨ p=«rabbi-chanina-b-chama» ∧ b

theorem gap (w b : Prop) : ¬(beginning «rav» w b ↔ beginning «rabbi-chanina-b-chama» w b) ↔ ¬(w ↔ b) := by
  have distinct : «rav» ≠ «rabbi-chanina-b-chama» := by decide
  unfold beginning at *
  grind

theorem both (w b : Prop) : beginning «rav» w b ∧ beginning «rabbi-chanina-b-chama» w b ↔ w ∧ b := by
  have distinct : «rav» ≠ «rabbi-chanina-b-chama» := by decide
  unfold beginning at *
  grind

end Talmud.MealBeginning
