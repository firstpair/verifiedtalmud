import VerifiedTalmud.Catalog

namespace Talmud.TreeEndOverlap
open Catalog
set_option autoImplicit false

def recognition (p : Person) (w : Nat) := p=«abaye» ∧ w<12 ∨ p=«rav-huna-b-r-yehoshua» ∧ w<8

theorem ends (w : Nat) (h : 4≤w) : recognition «rav-huna-b-r-yehoshua» w ↔ w-4<4 := by
  have distinct : «abaye» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold recognition at *
  grind

theorem gap (w : Nat) : (recognition «abaye» w ∧ ¬recognition «rav-huna-b-r-yehoshua» w) ↔ (4≤w-4 ∧ w-4<8) := by
  have distinct : «abaye» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold recognition at *
  grind

end Talmud.TreeEndOverlap
