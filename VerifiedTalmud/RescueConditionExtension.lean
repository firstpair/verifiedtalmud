import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 52b:15-17. One defense of Rav Hisda’s view broadens rescue beyond outside intervention.
MODEL: Test only the proposed rescue prerequisite. Treat self-rescue as equivalent for this argument without deciding the competing tradition.
-/
namespace Talmud.RescueConditionExtension
open Catalog

def test (v : Person) (r o s : Prop) := v=«rav-chisda» ∧ (o ∨ r ∧ s)

theorem criterion (o s : Prop) :
    test «rav-chisda» True o s ∧ ¬test «rav-chisda» False o s ↔ s ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (r s : Prop) :
    test «rav-chisda» r True s ∧ ¬test «rav-chisda» r False s ↔ ¬r ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.RescueConditionExtension
