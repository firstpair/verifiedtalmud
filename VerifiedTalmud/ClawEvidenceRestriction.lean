import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 53a:13. Abaye distinguishes an impression alone and then a dry claw from an actual moist claw.
MODEL: Test only the stated evidentiary exception, without inferring the underlying event.
-/
namespace Talmud.ClawEvidenceRestriction
open Catalog

def test (v : Person) (c m : Prop) := v=«abaye» ∧ (¬c ∨ (c ∧ ¬m))

theorem criterion (c m : Prop) :
    test «abaye» c m ∧ ¬test «abaye» True m ↔ ¬c ∧ m := by
  simp [test] at * <;> grind

theorem boundary (c m : Prop) :
    test «abaye» c m ∧ ¬test «abaye» c True ↔ c ∧ ¬m := by
  simp [test] at * <;> grind

end Talmud.ClawEvidenceRestriction
