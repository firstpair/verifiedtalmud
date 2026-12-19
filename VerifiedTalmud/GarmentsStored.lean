import VerifiedTalmud.Catalog
/-! 24a:1–4. Worn. Stored. -/
namespace Talmud.GarmentsStored
open Catalog

def paragraph1 : List String := ["לרבות", "את", "השחקים"]
def paragraph2 : List String := ["(ויקרא", "טז,", "כג)", "והניחם", "שם", "מלמד", "שטעונין", "גניזה", "ר'", "דוסא", "אומר", "ראוין", "הן", "לכהן", "הדיוט", "ומה", "תלמוד", "לומר", "והניחם", "שם", "שלא", "ישתמש", "בהן", "יום", "הכפורים", "אחר"]
def paragraph3 : List String := ["מאי", "לאו", "בהא", "קא", "מיפלגי", "דמר", "סבר", "עבודה", "היא", "ומר", "סבר", "לאו", "עבודה", "היא"]
def paragraph4 : List String := ["לא", "דכולי", "עלמא", "עבודה", "היא", "והכא", "בהא", "קא", "מיפלגי", "מר", "סבר", "צריכא", "קרא", "לרבויי", "ומר", "סבר", "לא", "צריכא", "קרא", "לרבויי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev stored5544 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["לרבות", "את", "השחקים"]) ∧
    (stored5544 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["והניחם", "שם", "מלמד", "שטעונין", "גניזה"]) ∧
    (stored5544 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarmentsStored
