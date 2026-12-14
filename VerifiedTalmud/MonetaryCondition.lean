import VerifiedTalmud.Catalog

namespace Talmud.MonetaryCondition
open Catalog
set_option autoImplicit false

def ruling (p : Person) (m v : Prop) := p=«rabbi-meir» ∧ ¬v ∨ p=«rabbi-yehudah-b-ilai» ∧ (v ↔ m)

theorem split (m v : Prop) (x : ruling «rabbi-meir» m v ∨ ruling «rabbi-yehudah-b-ilai» m v) : (v ↔ m ∧ ruling «rabbi-yehudah-b-ilai» m v) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold ruling at *
  grind

theorem overlap (m v : Prop) : (ruling «rabbi-meir» m v ∧ ruling «rabbi-yehudah-b-ilai» m v) ↔ ¬m ∧ ¬v := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold ruling at *
  grind

end Talmud.MonetaryCondition
