import VerifiedTalmud.Catalog

namespace Talmud.NedarimOpeningAttribution
open Catalog
set_option autoImplicit false

def objection (p : Person) (n l : Prop) := (p=«rabbi-meir» ∧ ¬n) ∨ (p=«rabbi-yehudah-b-ilai» ∧ ¬l)

theorem coverage (n l : Prop) : (objection «rabbi-meir» n l ∨ objection «rabbi-yehudah-b-ilai» n l) ↔ ¬(n ∧ l) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold objection at *
  grind

theorem separate (n l : Prop) : (¬(objection «rabbi-meir» n l ↔ objection «rabbi-yehudah-b-ilai» n l)) ↔ (n ↔ ¬l) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold objection at *
  grind

end Talmud.NedarimOpeningAttribution
