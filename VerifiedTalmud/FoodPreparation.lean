import VerifiedTalmud.Catalog

namespace Talmud.FoodPreparation
open Catalog
set_option autoImplicit false

def exception (p : Person) (f m : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (f ∨ m)

theorem extra (f m : Prop) : (exception «rabbi-yehudah-b-ilai» f m ∧ ¬f) ↔ m ∧ ¬f := by
  unfold exception at *
  grind

theorem agreement (f m : Prop) : (exception «rabbi-yehudah-b-ilai» f m ↔ f) ↔ (m → f) := by
  unfold exception at *
  grind

end Talmud.FoodPreparation
