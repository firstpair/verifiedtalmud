import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 13b:13-15. One interpretation of the reply to Moses averts judgments of a harsh master and a stubborn student.
MODEL: Test the stated concern where further appeals could prompt either judgment. Do not identify the other interpretations with this rationale.
-/
namespace Talmud.RefusingRepeatedAppeals
open Catalog

def test (v : Person) (p h s : Prop) := v=«moses» ∧ (p ∧ (h ∨ s))

theorem criterion (p h s : Prop) :
    test «moses» p h s ∧ ¬test «moses» p False s ↔ p ∧ h ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (p h s : Prop) :
    test «moses» p False s ∧ test «moses» p h False ↔ p ∧ h ∧ s := by
  simp [test] at * <;> grind

end Talmud.RefusingRepeatedAppeals
