import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 58a:11-13. Rav Yehuda transmits Rav’s account of the captives’ separate objections before mutual recognition.
MODEL: Treat either independent objection or recognition as sufficient to block the owners’ plan. Compare the branches with both objections in force and before recognition.
-/
namespace Talmud.SiblingRecognitionTiming
open Catalog

def test (v w : Person) (a b r : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (a ∨ b ∨ r)

theorem criterion (a b : Prop) :
    test «rav-yehudah-b-yechezkel» «rav» False b False ∧ test «rav-yehudah-b-yechezkel» «rav» a False False ↔ a ∧ b := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (a b r : Prop) (h : test «rav-yehudah-b-yechezkel» «rav» a b r) :
    (¬test «rav-yehudah-b-yechezkel» «rav» a b False ↔ ¬a ∧ ¬b ∧ r) ∧ (r → test «rav-yehudah-b-yechezkel» «rav» False False r) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.SiblingRecognitionTiming
