import VerifiedTalmud.Catalog

namespace Talmud.MealContinuation
open Catalog
set_option autoImplicit false

def interrupts (p : Person) (r s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (r ∧ s)

theorem different (r s : Prop) : (interrupts «rabbi-yehudah-b-ilai» r s ∧ ¬ interrupts «rabbi-yehudah-b-ilai» False s) ↔ r ∧ s := by
  unfold interrupts at *
  grind

theorem agreement (s : Prop) : (interrupts «rabbi-yehudah-b-ilai» True s ↔ interrupts «rabbi-yehudah-b-ilai» False s) ↔ ¬s := by
  unfold interrupts at *
  grind

end Talmud.MealContinuation
