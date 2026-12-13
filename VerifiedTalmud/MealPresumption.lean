import VerifiedTalmud.Catalog

namespace Talmud.MealPresumption
open Catalog
set_option autoImplicit false

def grounds (p : Person) (m a : Prop) := (p=«abaye» ∧ a) ∨ (p=«rava» ∧ (a ↔ m))

theorem difference (m a b : Prop) (h : grounds «abaye» m a) (k : grounds «rava» m b) : (a ∧ ¬b) ↔ ¬m := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold grounds at *
  grind

theorem agreement (m a b : Prop) (h : grounds «abaye» m a) (k : grounds «rava» m b) : (a ∧ b) ↔ m := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold grounds at *
  grind

end Talmud.MealPresumption
