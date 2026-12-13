import VerifiedTalmud.Catalog

namespace Talmud.SaltColors
open Catalog
set_option autoImplicit false

def prohibit (p : Person) (w : Prop) := (p=«rabbi-meir» ∧ ¬w) ∨ (p=«rabbi-yehudah-b-ilai» ∧ w)

theorem opposite (w : Prop) : (prohibit «rabbi-meir» w ↔ ¬prohibit «rabbi-yehudah-b-ilai» w) ∧ (prohibit «rabbi-meir» w ∨ prohibit «rabbi-yehudah-b-ilai» w) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold prohibit at *
  grind

theorem inference (w v : Prop) (x : prohibit «rabbi-meir» w) (y : prohibit «rabbi-yehudah-b-ilai» v) : ¬(w ↔ v) ∧ ¬prohibit «rabbi-meir» v ∧ ¬prohibit «rabbi-yehudah-b-ilai» w := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold prohibit at *
  grind

end Talmud.SaltColors
