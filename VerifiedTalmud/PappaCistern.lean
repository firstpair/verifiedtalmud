import VerifiedTalmud.Catalog

namespace Talmud.PappaCistern
open Catalog

/- SOURCE: Eruvin 19b:4–8.
MODELING: In Pappa’s whole-cubit examples use two cubits of allowance per side and subtract two one-cubit posts. Apply the respective ten and thirteen-and-one-third gap limits. Treat widths between eight and twelve discretely. -/

def needsPosts (p : Person) (width : Nat) :=
 (p=«rabbi-meir» ∧ (10<width+2)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (40<3*(width+2)))

theorem contrast (width : Nat) : needsPosts «rabbi-meir» width ∧ ¬needsPosts «rabbi-yehudah-b-ilai» width ↔ 9≤width ∧ width≤11 := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold needsPosts; grind

theorem intersection (width : Nat) : needsPosts «rabbi-meir» width ∧ needsPosts «rabbi-yehudah-b-ilai» width ↔ 12≤width := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold needsPosts; grind

end Talmud.PappaCistern
