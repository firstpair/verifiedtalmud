import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 30b:13-15. Rabbi Yehuda and Rabbi Yose differ over the significance of withholding pure items from scholars.
MODEL: Model an observed refusal explained either by personal slight or by heightened priestly practice. The latter is an alternative to an inference of insult, not proof about motives.
-/
namespace Talmud.PriestlyTrustInterpretation
open Catalog

def test (v : Person) (r c s : Prop) := r ∧ (v=«rabbi-yehudah-b-ilai» ∧ s ∨ v=«rabbi-yose-b-chalafta» ∧ c ∧ ¬s)

theorem criterion (r c : Prop) :
    test «rabbi-yehudah-b-ilai» r c True ∧ test «rabbi-yose-b-chalafta» r c False ↔ r ∧ c := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (r c s : Prop) (h : test «rabbi-yose-b-chalafta» r c s) :
    ¬test «rabbi-yehudah-b-ilai» r c s ∧ test «rabbi-yehudah-b-ilai» r c (¬s) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.PriestlyTrustInterpretation
