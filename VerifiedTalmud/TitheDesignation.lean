import VerifiedTalmud.Catalog

namespace Talmud.TitheDesignation
open Catalog
set_option autoImplicit false

def effect (p : Person) (m r : Prop) := p=«rabbi-meir» ∧ ¬m ∧ ¬r ∨ p=«rabbi-yehudah-b-ilai» ∧ m ∧ r

theorem exception (m r : Prop) (x : m) (y : ¬r) : ¬effect «rabbi-meir» m r ∧ ¬effect «rabbi-yehudah-b-ilai» m r := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold effect at *
  grind

theorem allocation (m r : Prop) : (effect «rabbi-meir» m r ∨ effect «rabbi-yehudah-b-ilai» m r) ↔ (m ↔ r) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold effect at *
  grind

end Talmud.TitheDesignation
