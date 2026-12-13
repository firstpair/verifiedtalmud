import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 38b:14-16. Rava reads the exclusion as directed at taking possession to sell while Rav Sheshet argues for complete exclusion.
MODEL: Test compatibility with the two prohibitions, assuming that selling requires taking control. Passing the narrower test does not imply positive authorization.
-/
namespace Talmud.AbsentOwnersSaleScope
open Catalog

def test (v : Person) (d s : Prop) := (s → d) ∧ (v=«rava» ∧ ¬s ∨ v=«rav-sheshet» ∧ ¬d)

theorem criterion (d s : Prop) :
    test «rava» d s ∧ ¬test «rav-sheshet» d s ↔ d ∧ ¬s := by
  simp [test,«rava»,«rav-sheshet»] at * <;> grind

theorem boundary (d s : Prop) :
    (test «rava» d s ∨ test «rava» d (¬s)) ∧ ¬(test «rav-sheshet» d s ∨ test «rav-sheshet» d (¬s)) ↔ d := by
  simp [test,«rava»,«rav-sheshet»] at * <;> grind

end Talmud.AbsentOwnersSaleScope
