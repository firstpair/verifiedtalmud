import VerifiedTalmud.Catalog

namespace Talmud.DoughTerritory
open Catalog
set_option autoImplicit false

def verdict (p : Person) (j c : Prop) := j ∧ (p=«rabbi-meir» ∧ ¬c ∨ p=«rabbi-yehudah-b-ilai» ∧ c)

theorem different (j c : Prop) (x : verdict «rabbi-meir» j c) : verdict «rabbi-yehudah-b-ilai» j (¬c) ∧ ¬verdict «rabbi-yehudah-b-ilai» j c := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold verdict at *
  grind

theorem scope (j c : Prop) : (¬verdict «rabbi-meir» j c ∧ ¬verdict «rabbi-yehudah-b-ilai» j c) ↔ ¬j := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold verdict at *
  grind

end Talmud.DoughTerritory
