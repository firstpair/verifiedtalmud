import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 67a:5-8. Rav Hisda asks Rav Sheshet about houses connected by a partition first erected on the Sabbath.
MODEL: Compare two readings of permission for inter-courtyard renunciation. One requires earlier ability to join, the other only present ability. Rav Sheshet rejects the latter extension.
-/
namespace Talmud.CourtyardTimingQuestion
open Catalog

def test (v w : Person) (p e y : Prop) := v=«rav-chisda» ∧ w=«rav-sheshet» ∧ (p ∧ (e → y))

theorem criterion (p y : Prop) :
    test «rav-chisda» «rav-sheshet» p False y ∧ ¬test «rav-chisda» «rav-sheshet» p True y ↔ p ∧ ¬y := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

theorem boundary (p e y : Prop) (h : ¬test «rav-chisda» «rav-sheshet» p e y) (q : p) :
    e ∧ ¬y ∧ test «rav-chisda» «rav-sheshet» p e True := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

end Talmud.CourtyardTimingQuestion
