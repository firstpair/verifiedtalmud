import VerifiedTalmud.Catalog

namespace Talmud.AbsentResidentReturn
open Catalog
set_option autoImplicit false

def bars (p : Person) (j r : Prop) := p=«rabbi-meir» ∧ ((j ∧ r) ∨ (¬j ∧ r))

theorem uniform (j r : Prop) : (bars «rabbi-meir» j r ↔ r) ∧ (bars «rabbi-meir» j r ↔ bars «rabbi-meir» (¬j) r) := by
  unfold bars at *
  grind

theorem contrast (j k r w : Prop) (x : bars «rabbi-meir» j r) (h : ¬bars «rabbi-meir» k w) : r ∧ ¬w ∧ r≠w := by
  unfold bars at *
  grind

end Talmud.AbsentResidentReturn
