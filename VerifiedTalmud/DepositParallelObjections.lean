import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 34b:21. Rav Pappa and Rav Huna son of Rav Yehoshua question why Rabbi Shimon raises two distinctions despite a verbal analogy.
MODEL: For this objection let an accepted analogy bypass defects from external administration and deliberate falsehood. Otherwise require ordinary parity on both points.
-/
namespace Talmud.DepositParallelObjections
open Catalog

def test (v w : Person) (g a d : Prop) := v=«rav-pappa» ∧ w=«rav-huna-b-r-yehoshua» ∧ (g ∨ (a ∧ d))

theorem criterion (a d : Prop) :
    test «rav-pappa» «rav-huna-b-r-yehoshua» True a d ∧ ¬test «rav-pappa» «rav-huna-b-r-yehoshua» False a d ↔ ¬a ∨ ¬d := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (g d : Prop) :
    (test «rav-pappa» «rav-huna-b-r-yehoshua» g True d ∧ ¬test «rav-pappa» «rav-huna-b-r-yehoshua» g False d) ↔ ¬g ∧ d := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.DepositParallelObjections
