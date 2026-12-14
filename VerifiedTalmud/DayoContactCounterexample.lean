import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 25a:9-10. Rav Pappa asks Abaye why a ceiling cannot preserve contact impurity while excluding carrying.
MODEL: Model consequences of the narrower inference and the proposed broader conclusion separately. A selector applies the ceiling and the flags record which routes the inquiry tests.
-/
namespace Talmud.DayoContactCounterexample
open Catalog

def test (v w : Person) (c t b : Prop) := v=«rav-pappa» ∧ w=«abaye» ∧ (t ∨ ¬c ∧ b)

theorem criterion (t b : Prop) :
    test «rav-pappa» «abaye» False t b ∧ ¬test «rav-pappa» «abaye» True t b ↔ ¬t ∧ b := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

theorem boundary (t b : Prop) (q : test «rav-pappa» «abaye» True t b) :
    test «rav-pappa» «abaye» False t (¬b) ∧ test «rav-pappa» «abaye» True t (¬b) := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

end Talmud.DayoContactCounterexample
