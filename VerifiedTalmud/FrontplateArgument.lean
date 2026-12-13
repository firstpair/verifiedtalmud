import VerifiedTalmud.Catalog

namespace Talmud.FrontplateArgument
open Catalog
set_option autoImplicit false

def cover (p : Person) (a i r : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ((a ∧ i → r))

theorem objection (a i : Prop) : ¬ cover «rabbi-yehoshua-b-hananyah» a i False ↔ a ∧ i := by
  unfold cover at *
  grind

theorem necessity (a i r : Prop) (h : cover «rabbi-yehoshua-b-hananyah» a i r) (k : a) : (¬r → ¬i) ∧ (i → r) := by
  unfold cover at *
  grind

end Talmud.FrontplateArgument
