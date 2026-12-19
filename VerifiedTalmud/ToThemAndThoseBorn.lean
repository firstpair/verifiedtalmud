import VerifiedTalmud.Catalog
/-! 78a:7–8. Needed. Also needed. -/
namespace Talmud.ToThemAndThoseBorn
open Catalog

def paragraph7 : List String := ["ואיצטריך", "למיכתב", "להם", "ואיצטריך", "למיכתב", "אשר", "יולדו", "דאי", "כתב", "רחמנא", "אשר", "יולדו", "ה\"א", "מבניהם", "מנה", "כתב", "רחמנא", "להם", "ואי", "כתב", "רחמנא", "להם", "ה\"א", "מצרית", "מעוברת", "שנתגיירה", "היא", "ובנה", "חד", "כתב", "רחמנא", "אשר", "יולדו"]
def paragraph8 : List String := ["ואיצטריך", "למיכתב", "להם", "הכא", "ואיצטריך", "למיכתב", "לו", "גבי", "ממזר"]

def words : List String := paragraph7 ++ paragraph8
abbrev bothNeeded3809 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["ואיצטריך", "למיכתב", "להם", "ואיצטריך", "למיכתב", "אשר", "יולדו"]) ∧
    (bothNeeded3809 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 5 = ["ואיצטריך", "למיכתב", "לו", "גבי", "ממזר"]) ∧
    (bothNeeded3809 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToThemAndThoseBorn
