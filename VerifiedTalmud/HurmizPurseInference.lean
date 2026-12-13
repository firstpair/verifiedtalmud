import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 8a:18. Abaye interprets Ifra Hurmiz’s earmarked gift through the teaching about orphans even in the case of redeeming captives.
MODEL: Separate suitability for the donor’s great-mitzva condition from authority to impose a contribution. Assume the emphatic even marks exceptional importance, a premise of Abaye’s inference. The closing words of the inference continue off this side.
-/
namespace Talmud.HurmizPurseInference
open Catalog

def test (v w : Person) (e g c : Prop) := v=«ifera-hurmiz» ∧ w=«abaye» ∧ ((e → g) ∧ ¬c)

theorem criterion (e g c : Prop) (h : test «ifera-hurmiz» «abaye» e g c) (q : e) :
    g ∧ ¬c ∧ ¬(g → c) := by
  simp [test,«ifera-hurmiz»,«abaye»] at * <;> grind

theorem boundary (g c : Prop) :
    test «ifera-hurmiz» «abaye» False g c ∧ ¬test «ifera-hurmiz» «abaye» True g c ↔ ¬g ∧ ¬c := by
  simp [test,«ifera-hurmiz»,«abaye»] at * <;> grind

end Talmud.HurmizPurseInference
