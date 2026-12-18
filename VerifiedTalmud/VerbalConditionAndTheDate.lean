import VerifiedTalmud.Catalog
/-! 72b:1–2. The flag says whether one follows “our Rabbis”. Our Rabbis permitted her. -/
namespace Talmud.VerbalConditionAndTheDate
open Catalog

def paragraph1 : List String := ["אי", "א\"ר", "יוסי", "בעל", "פה", "אי", "לא", "אמר"]
def paragraph2 : List String := ["ומי", "מספקא", "ליה", "והתנן", "ה\"ז", "גיטך", "אם", "לא", "באתי", "מכאן", "ועד", "י\"ב", "חדש", "ומת", "בתוך", "י\"ב", "חדש", "אינו", "גט", "ותני", "עלה", "רבותינו", "התירוה", "להינשא"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted3285 (rabbis : Bool) : Bool := rabbis

theorem textualCase  :
    ((words.drop 0).take 8 = ["אי", "א\"ר", "יוסי", "בעל", "פה", "אי", "לא", "אמר"]) ∧
    (permitted3285 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["ותני", "עלה", "רבותינו", "התירוה", "להינשא"]) ∧
    (permitted3285 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerbalConditionAndTheDate
