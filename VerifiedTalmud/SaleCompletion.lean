import VerifiedTalmud.Catalog

namespace Talmud.SaleCompletion
open Catalog
set_option autoImplicit false

def sale (p : Person) (t c r : Prop) := p=«rabbi-meir» ∧ ((t → ¬r) ∧ (c → r))

theorem distinct (t c r : Prop) (x : sale «rabbi-meir» t c r) : ¬(t ∧ c) ∧ (c → ¬t) := by
  unfold sale at *
  grind

theorem afterwards (t c : Prop) : (sale «rabbi-meir» t c True ∨ sale «rabbi-meir» t c False) ↔ ¬(t ∧ c) := by
  unfold sale at *
  grind

end Talmud.SaleCompletion
