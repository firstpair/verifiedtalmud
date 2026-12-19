import VerifiedTalmud.Catalog
/-! 5b:3–4. Asked. Stored or attached. -/
namespace Talmud.FirstIntercourseOnSabbath
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "מהו", "לבעול", "בתחלה", "בשבת", "דם", "מיפקד", "פקיד", "או", "חבורי", "מיחבר"]
def paragraph4 : List String := ["ואם", "תימצי", "לומר", "דם", "מיפקד", "פקיד", "לדם", "הוא", "צריך", "ושרי", "או", "דלמא", "לפתח", "הוא", "צריך", "ואסיר"]

def words : List String := paragraph3 ++ paragraph4
abbrev asked5076 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["מהו", "לבעול", "בתחלה", "בשבת"]) ∧
    (asked5076 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["דם", "מיפקד", "פקיד", "או", "חבורי", "מיחבר"]) ∧
    (asked5076 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstIntercourseOnSabbath
