import VerifiedTalmud.Catalog

namespace Talmud.BranchAllocation
open Catalog
set_option autoImplicit false

def owner (p : Person) (s b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (s ∨ b)

theorem switching (s b : Prop) : (owner «rabbi-yehudah-b-ilai» s b ∧ ¬b) ↔ s ∧ ¬b := by
  unfold owner at *
  grind

theorem stable (s b : Prop) : (owner «rabbi-yehudah-b-ilai» s b ↔ owner «rabbi-yehudah-b-ilai» (¬s) b) ↔ b := by
  unfold owner at *
  grind

end Talmud.BranchAllocation
