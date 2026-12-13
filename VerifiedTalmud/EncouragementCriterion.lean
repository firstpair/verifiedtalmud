import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 85b:8. Rav Pappa offers a High Priest case to separate a Torah-status rationale from an encouragement rationale.
MODEL: Compare the two proposed positive grounds as predicates. Let one flag indicate a Torah bar and the other his encouragement. Do not infer a ruling on other cases.
-/
namespace Talmud.EncouragementCriterion
open Catalog

def test (v : Person) (b t h : Prop) := v=«rav-pappa» ∧ ((b ∧ t ∨ ¬b ∧ h))

theorem criterion (t h : Prop) :
    test «rav-pappa» True t h ∧ ¬test «rav-pappa» False t h ↔ t ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (t h : Prop) :
    (test «rav-pappa» True t h ↔ test «rav-pappa» False t h) ↔ (t ↔ h) := by
  simp [test] at * <;> grind

end Talmud.EncouragementCriterion
