import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 20b:14. Rav Yosef qualifies the assumed benefit to wine by citing the sensitivity of local wine even to lamp smoke.
MODEL: Within the stated rationale compare ordinary wine with local wine l under the relevant smoke s. A foul odor b supplies the independent barn objection. Test the modeled objections only.
-/
namespace Talmud.LocalWineSmokeQualification
open Catalog

def test (v : Person) (l s b : Prop) := v=«rav-yosef-b-chiyya» ∧ (b ∨ (l ∧ s))

theorem criterion (s b : Prop) :
    test «rav-yosef-b-chiyya» True s b ∧ ¬test «rav-yosef-b-chiyya» False s b ↔ s ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (l s b : Prop) :
    test «rav-yosef-b-chiyya» l s b ∧ ¬test «rav-yosef-b-chiyya» l False b ↔ l ∧ s ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.LocalWineSmokeQualification
