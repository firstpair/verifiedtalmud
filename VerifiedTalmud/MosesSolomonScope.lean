import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 21b:11-13. The alternative reading permits a royal equal to Moses while restricting the uniqueness statement to prophets.
MODEL: Model the proposed comparison with Solomon as king. The exclusion applies to a prophet or, under the broad reading, anyone. Compare scope alone and leave the unnamed transmission undecided.
-/
namespace Talmud.MosesSolomonScope
open Catalog

def test (v w : Person) (p b e : Prop) := v=«moses» ∧ w=«king-solomon» ∧ ((p ∨ b → ¬e))

theorem criterion (p e : Prop) :
    test «moses» «king-solomon» p False e ∧ ¬test «moses» «king-solomon» p True e ↔ ¬p ∧ e := by
  simp [test,«moses»,«king-solomon»] at * <;> grind

theorem boundary (p b e : Prop) (h : test «moses» «king-solomon» p b e) :
    test «moses» «king-solomon» p b (¬e) ↔ ¬p ∧ ¬b := by
  simp [test,«moses»,«king-solomon»] at * <;> grind

end Talmud.MosesSolomonScope
