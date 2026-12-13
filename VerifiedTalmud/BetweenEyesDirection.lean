import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 36a:9-10. Rava argues from phylacteries for exemption, whereas Abaye points to the reverse use of the analogy for location.
MODEL: Distinguish the property transferred. Record only the conditional inference of each reading. t and b are exemptions, h and p are high placement in the baldness and phylactery passages.
-/
namespace Talmud.BetweenEyesDirection
open Catalog

def test (v : Person) (t b h p : Prop) := (v=«rava» ∧ (t → b)) ∨ (v=«abaye» ∧ (h → p))

theorem criterion (b p : Prop) :
    test «rava» True b True p ∧ test «abaye» True b True p ↔ b ∧ p := by
  simp [test,«rava»,«abaye»] at * <;> grind

theorem boundary (b p : Prop) :
    test «rava» True b True p ∧ ¬test «abaye» True b True p ↔ b ∧ ¬p := by
  simp [test,«rava»,«abaye»] at * <;> grind

end Talmud.BetweenEyesDirection
