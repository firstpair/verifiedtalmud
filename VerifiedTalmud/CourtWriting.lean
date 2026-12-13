import VerifiedTalmud.Catalog

namespace Talmud.CourtWriting
open Catalog
set_option autoImplicit false

def delegate (p : Person) (w : Prop) := (p=«rabbi-meir» ∨ p=«rabbi-hanina-a-man-of-ono») ∧ ¬w

theorem court (w : Prop) : (delegate «rabbi-meir» w ∧ delegate «rabbi-hanina-a-man-of-ono» w) ↔ ¬w := by
  have distinct : «rabbi-meir» ≠ «rabbi-hanina-a-man-of-ono» := by decide
  unfold delegate at *
  grind

theorem limit (w : Prop) (x : delegate «rabbi-hanina-a-man-of-ono» w) : delegate «rabbi-meir» w ∧ ¬delegate «rabbi-meir» (¬w) := by
  have distinct : «rabbi-meir» ≠ «rabbi-hanina-a-man-of-ono» := by decide
  unfold delegate at *
  grind

end Talmud.CourtWriting
