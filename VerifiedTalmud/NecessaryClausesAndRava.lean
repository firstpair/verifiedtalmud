import VerifiedTalmud.Catalog
/-! 11b:11. The first flag says the first clause needs both parts, the second that the latter clause needs them. If the first clause needs them, the latter repeats them for its sake. Then the mishna would not teach both parts twice. -/
namespace Talmud.NecessaryClausesAndRava
open Catalog

def words : List String := ["א\"ל", "רבא", "הכי", "השתא", "אי", "אמרת", "בשלמא", "רישא", "צריכא", "סיפא", "לא", "צריכא", "תני", "סיפא", "דלא", "צריכא", "משום", "רישא", "דצריכא", "אלא", "אי", "אמרת", "רישא", "לא", "צריכא", "סיפא", "לא", "צריכא", "תני", "רישא", "דלא", "צריכא", "ותני", "סיפא", "דלא", "צריכא"]

abbrev justified (firstNeeded latterNeeded : Bool) : Bool := firstNeeded || latterNeeded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["רבא", "הכי", "השתא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["אי", "אמרת", "בשלמא", "רישא", "צריכא", "סיפא", "לא", "צריכא"]) ∧
    (justified true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 9 = ["אלא", "אי", "אמרת", "רישא", "לא", "צריכא", "סיפא", "לא", "צריכא"]) ∧
    (justified false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NecessaryClausesAndRava
