import VerifiedTalmud.Catalog
/-! 53b:1. The opening corrects the description to resemblance to a sacrifice. The visible form alone suffices for the prohibition. The answer reconciles the incident with Rav’s statement. For other meat specifying Passover is decisive. -/
namespace Talmud.RoastedWholeOrExpresslyDesignated
open Catalog

def words : List String := ["קרוב", "להאכיל", "את", "ישראל", "קדשים", "בחוץ", "מקולס", "אין", "שאין", "מקולס", "לא", "אמרי", "מקולס", "לא", "שנא", "אמר", "לא", "שנא", "לא", "אמר", "שאינו", "מקולס", "פירש", "אין", "לא", "פירש", "לא"]

abbrev concern783 (whole specified : Bool) := whole || specified

theorem textualCase (s : Bool) :
    ((words.drop 0).take 6 = ["קרוב", "להאכיל", "את", "ישראל", "קדשים", "בחוץ"] ∧
     (words.drop 12).take 8 = ["מקולס", "לא", "שנא", "אמר", "לא", "שנא", "לא", "אמר"]) ∧
    (concern783 true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    ((words.drop 20).take 7 = ["שאינו", "מקולס", "פירש", "אין", "לא", "פירש", "לא"]) ∧
    (concern783 w true ≠ concern783 w false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RoastedWholeOrExpresslyDesignated
