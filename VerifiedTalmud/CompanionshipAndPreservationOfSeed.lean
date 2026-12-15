import VerifiedTalmud.Catalog
/-! 6a:4. Model the companionship hypothesis by preserving other fitness requirements independently of reproductive capacity. Use capacity to reproduce as the additional condition without inferring it solely from age. -/
namespace Talmud.CompanionshipAndPreservationOfSeed
open Catalog

def words : List String := ["והשתא", "דנפקא", "ליה", "מאתך", "לחיות", "זרע", "ל\"ל", "אי", "מאתך", "הוה", "אמינא", "לצוותא", "בעלמא", "ואפילו", "זקן", "ואפילו", "סריס", "כתב", "רחמנא", "זרע"]

abbrev qualifies (seed otherFit fertile : Bool) := otherFit && (!seed || fertile)

theorem textualCase (f : Bool) :
    ((words.drop 7).take 6 = ["אי", "מאתך", "הוה", "אמינא", "לצוותא", "בעלמא"]) ∧
    (qualifies false f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f p : Bool) :
    ((words.drop 13).take 7 = ["ואפילו", "זקן", "ואפילו", "סריס", "כתב", "רחמנא", "זרע"]) ∧
    (qualifies false f p ≠ qualifies true f p ↔ f = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.CompanionshipAndPreservationOfSeed
