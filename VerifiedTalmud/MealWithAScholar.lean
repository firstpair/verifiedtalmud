import VerifiedTalmud.Catalog
/-! 64a:8. The flag says whether a Torah scholar is present at the meal. Enjoying the splendor of the Divine Presence. -/
namespace Talmud.MealWithAScholar
open Catalog

def words : List String := ["אלא", "לומר", "לך", "כל", "הנהנה", "מסעודה", "שתלמיד", "חכם", "שרוי", "בתוכה", "כאילו", "נהנה", "מזיו", "שכינה:"]

abbrev splendor2458 (scholarPresent : Bool) : Bool := scholarPresent

theorem textualCase  :
    ((words.drop 3).take 7 = ["כל", "הנהנה", "מסעודה", "שתלמיד", "חכם", "שרוי", "בתוכה"]) ∧
    (splendor2458 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["כאילו", "נהנה", "מזיו", "שכינה:"]) ∧
    (splendor2458 true = true ∧ splendor2458 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MealWithAScholar
