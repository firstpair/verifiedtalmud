import VerifiedTalmud.Catalog
/-! 30a:1–2. The flag says whether it came from a second degree. He brought the case of one lacking atonement. -/
namespace Talmud.ThirdFromSecond
open Catalog

def paragraph1 : List String := ["שלישי", "הבא", "מחמת", "שני", "דשני", "גופיה", "אסור", "בחולין", "אינו", "דין", "שעושה", "רביעי", "בקודש"]
def paragraph2 : List String := ["וכי", "תימא", "משום", "דאיכא", "למיפרך", "מה", "לטבול", "יום", "שכן", "אב", "הטומאה", "הא", "אייתינה", "ממחוסר", "כיפורים", "ולא", "פרכיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev fourth3229 (fromSecond : Bool) : Bool := fromSecond

theorem textualCase  :
    ((words.drop 0).take 4 = ["שלישי", "הבא", "מחמת", "שני"]) ∧
    (fourth3229 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["הא", "אייתינה", "ממחוסר", "כיפורים", "ולא", "פרכיה"]) ∧
    (fourth3229 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdFromSecond
