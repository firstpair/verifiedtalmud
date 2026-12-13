import VerifiedTalmud.Catalog

namespace Talmud.TestimonyWeight
open Catalog

/- SOURCE: Shevuot 42a:9.
MODELING: Huna son of Joshua contrasts majority appraisal with opposing qualified witness groups. Equal evidentiary standing means no preference by size alone. -/

def tie (p : Person) (left : Nat) (right : Nat) := p=«rav-huna-b-r-yehoshua» ∧ 2≤left ∧ 2≤right

def majority (left : Nat) (right : Nat) := 2*left>left+right

theorem majorityWithoutPriority (left : Nat) (right : Nat) (extra : Nat) : tie «rav-huna-b-r-yehoshua» left right → left>right → majority left right ∧ tie «rav-huna-b-r-yehoshua» (left+extra) right := by
  unfold tie majority at *
  grind

theorem reportedExtreme  : tie «rav-huna-b-r-yehoshua» 100 2 ∧ majority 100 2 ∧ ¬majority 2 100 := by
  unfold tie majority at *
  grind

end Talmud.TestimonyWeight
