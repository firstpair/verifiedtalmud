import VerifiedTalmud.Catalog

namespace Talmud.InsulationDryness
open Catalog
set_option autoImplicit false

def permit (p : Person) (s f d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((s ∧ ¬f) ∨ (¬s ∧ d))

theorem drying (s f : Prop) : (permit «rabbi-yehudah-b-ilai» s f True ∧ ¬permit «rabbi-yehudah-b-ilai» s f False) ↔ ¬s := by
  unfold permit at *
  grind

theorem changeGrade (s d : Prop) : (permit «rabbi-yehudah-b-ilai» s False d ∧ ¬permit «rabbi-yehudah-b-ilai» s True d) ↔ s := by
  unfold permit at *
  grind

end Talmud.InsulationDryness
