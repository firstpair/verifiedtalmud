import VerifiedTalmud.Catalog
/-! 74a:1–3. The flag marks a sinner’s meal offering. Like an Israelite’s, a handful is removed. The flag marks a priest’s offering. The handful and the remainder are each burned by themselves; nothing is eaten. -/
namespace Talmud.PriestsSinnersMealOffering
open Catalog

def paragraph1 : List String := ["מנחת", "חוטא", "של", "כהנים", "כמנחת", "חוטא", "של", "ישראל", "מה", "מנחת", "חוטא", "של", "ישראל", "נקמצת", "אף", "מנחת", "חוטא", "של", "כהנים", "נקמצת"]
def paragraph2 : List String := ["אי", "מה", "מנחת", "חוטא", "של", "ישראל", "נקמצת", "ושיריה", "נאכלין", "אף", "מנחת", "חוטא", "של", "כהנים", "נקמצת", "ושיריה", "נאכלין"]
def paragraph3 : List String := ["תלמוד", "לאמר", "(ויקרא", "ה,", "יג)", "לכהן", "כמנחה", "לכהן", "כמנחה", "ולא", "לאשים", "כמנחה", "הא", "כיצד", "קומץ", "קרב", "בעצמו", "ושירים", "קריבין", "בעצמן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev eaten (priestsOffering : Bool) : Bool := !priestsOffering
abbrev handfulRemoved (sinners : Bool) : Bool := sinners

theorem textualCase (s : Bool) :
    ((words.drop 8).take 12 = ["מה", "מנחת", "חוטא", "של", "ישראל", "נקמצת", "אף", "מנחת", "חוטא", "של", "כהנים", "נקמצת"]) ∧
    (handfulRemoved s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    ((words.drop 49).take 8 = ["הא", "כיצד", "קומץ", "קרב", "בעצמו", "ושירים", "קריבין", "בעצמן"]) ∧
    (eaten p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriestsSinnersMealOffering
