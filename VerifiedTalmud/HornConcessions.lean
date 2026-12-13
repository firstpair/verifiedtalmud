import VerifiedTalmud.Catalog

namespace Talmud.HornConcessions
open Catalog

/- SOURCE: Rosh Hashanah 26b:7–12.
MODELING: Compare Levi and Judah on Rosh Hashanah and the Jubilee alone. Use true for a Jubilee occasion. Curved refers to the preferred instrument. -/

def curved (p : Person) (jubilee : Prop) :=
 (p=«rabbi-levi» ∧ (True)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (¬jubilee))

theorem contrast (jubilee : Prop) : curved «rabbi-levi» jubilee ∧ ¬curved «rabbi-yehudah-b-ilai» jubilee ↔ jubilee := by
  have ne : «rabbi-levi» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold curved; grind

theorem intersection (jubilee : Prop) : (curved «rabbi-levi» jubilee ↔ curved «rabbi-yehudah-b-ilai» jubilee) ↔ ¬jubilee := by
  have ne : «rabbi-levi» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold curved; grind

end Talmud.HornConcessions
