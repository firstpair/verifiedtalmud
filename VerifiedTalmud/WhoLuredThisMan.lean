import VerifiedTalmud.Catalog
/-! 38a:17. The flag says whether he is an adulterer. Proverbs 6:32: the adulterer lacks understanding. -/
namespace Talmud.WhoLuredThisMan
open Catalog

def words : List String := ["(משלי", "ט,", "ד)", "מי", "פתי", "יסור", "הנה", "חסר", "לב", "אמרה", "לו", "אמר", "הקדוש", "ברוך", "הוא", "מי", "פתאו", "לזה", "אשה", "אמרה", "לו", "דכתיב", "(משלי", "ו,", "לב)", "נואף", "אשה", "חסר", "לב"]

abbrev lacksSense2554 (adulterer : Bool) : Bool := adulterer

theorem textualCase  :
    ((words.drop 3).take 8 = ["מי", "פתי", "יסור", "הנה", "חסר", "לב", "אמרה", "לו"]) ∧
    (lacksSense2554 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 4 = ["נואף", "אשה", "חסר", "לב"]) ∧
    (lacksSense2554 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoLuredThisMan
