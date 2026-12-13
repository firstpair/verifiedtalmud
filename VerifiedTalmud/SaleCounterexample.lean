import VerifiedTalmud.Catalog

namespace Talmud.SaleCounterexample
open Catalog
set_option autoImplicit false

def comparison (p : Person) (s a r : Prop) := p=«rabbi-meir» ∧ ((s ∧ ¬r → ¬a))

theorem objection (a r : Prop) (h : comparison «rabbi-meir» True a r) (x : a) : r ∧ ¬comparison «rabbi-meir» True a False := by
  unfold comparison at *
  grind

theorem scope (s a : Prop) : (comparison «rabbi-meir» s a True ∧ ¬comparison «rabbi-meir» s a False) ↔ s ∧ a := by
  unfold comparison at *
  grind

end Talmud.SaleCounterexample
