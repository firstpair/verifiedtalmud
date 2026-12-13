import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 25b:3. Rabbi Meir and Rabbi Eliezer contrast transfer for large livestock with lifting for small livestock.
MODEL: Compare the presence of the named modes alone without denying other modes or assigning the sages a broader rule.
-/
namespace Talmud.SmallLivestockAcquisition
open Catalog

def test (v w : Person) (l t u : Prop) := v=«rabbi-meir» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (l ∧ t ∨ ¬l ∧ u)

theorem criterion (t u : Prop) :
    test «rabbi-meir» «rabbi-eliezer-b-hyrcanus» True t u ∧ test «rabbi-meir» «rabbi-eliezer-b-hyrcanus» False t u ↔ t ∧ u := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (l t u : Prop) :
    test «rabbi-meir» «rabbi-eliezer-b-hyrcanus» l t u ∧ ¬test «rabbi-meir» «rabbi-eliezer-b-hyrcanus» (¬l) t u ↔ (l ↔ t) ∧ (t ↔ ¬u) := by
  simp [test,«rabbi-meir»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.SmallLivestockAcquisition
