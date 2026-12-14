import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 30a:5-6. Abaye explains Rabbi Nehunya ben HaKana’s extension of the monetary exemption by shared harm language.
MODEL: Compare exemption on a human ground alone with its extension to the heavenly ground in the question. Hold the underlying monetary claim fixed.
-/
namespace Talmud.HarmExemptionAnalogy
open Catalog

def test (v w : Person) (h l s : Prop) := v=«abaye» ∧ w=«rabbi-nehunya-b-hakanah» ∧ (h ∨ s ∧ l)

theorem criterion (h l : Prop) :
    test «abaye» «rabbi-nehunya-b-hakanah» h l True ∧ ¬test «abaye» «rabbi-nehunya-b-hakanah» h l False ↔ ¬h ∧ l := by
  simp [test,«abaye»,«rabbi-nehunya-b-hakanah»] at * <;> grind

theorem boundary (h l : Prop) :
    (test «abaye» «rabbi-nehunya-b-hakanah» h l True ↔ test «abaye» «rabbi-nehunya-b-hakanah» l h True) ∧ ((test «abaye» «rabbi-nehunya-b-hakanah» h l False ↔ test «abaye» «rabbi-nehunya-b-hakanah» l h False) ↔ (h ↔ l)) := by
  simp [test,«abaye»,«rabbi-nehunya-b-hakanah»] at * <;> grind

end Talmud.HarmExemptionAnalogy
