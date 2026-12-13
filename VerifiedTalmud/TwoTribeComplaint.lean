import VerifiedTalmud.Catalog

namespace Talmud.TwoTribeComplaint
open Catalog
set_option autoImplicit false

def contrary (p : Person) (j b : Prop) := p=«rava» ∧ (¬j ∧ ¬b)

theorem uniform (j b : Prop) (x : j ↔ b) : (contrary «rava» j b ↔ ¬(j ∨ b)) ∧ (¬contrary «rava» j b → j ∧ b) := by
  unfold contrary at *
  grind

theorem mixed (j b : Prop) : (¬contrary «rava» j b ∧ ¬(j ∧ b)) ↔ (j ↔ ¬b) := by
  unfold contrary at *
  grind

end Talmud.TwoTribeComplaint
