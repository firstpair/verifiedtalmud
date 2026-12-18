import VerifiedTalmud.Catalog
/-! 98b:6–7. The flag says whether the agent adds to the host’s words. One piece by the host’s consent and one by his. -/
namespace Talmud.OneFromTheHostOneFromMe
open Catalog

def paragraph6 : List String := ["אי", "אמרת", "בשלמא", "מוסיף", "על", "דבריו", "הוי", "משום", "הכי", "בעל", "הבית", "מעל", "אלא", "אי", "אמרת", "מעביר", "על", "דבריו", "הוי", "בעל", "הבית", "אמאי", "מעל", "והתנן", "השליח", "שעשה", "שליחותו", "בעל", "הבית", "מעל", "לא", "עשה", "שליחותו", "שליח", "מעל"]
def paragraph7 : List String := ["הכא", "במאי", "עסקינן", "דאמר", "להו", "טלו", "אחת", "מדעתו", "של", "בעל", "הבית", "ואחת", "מדעתי", "ושקלו", "אינהו", "תלת"]

def words : List String := paragraph6 ++ paragraph7
abbrev hostLiable2677 (addsToWords : Bool) : Bool := addsToWords

theorem textualCase  :
    ((words.drop 0).take 7 = ["אי", "אמרת", "בשלמא", "מוסיף", "על", "דבריו", "הוי"]) ∧
    (hostLiable2677 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 10 = ["דאמר", "להו", "טלו", "אחת", "מדעתו", "של", "בעל", "הבית", "ואחת", "מדעתי"]) ∧
    (hostLiable2677 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneFromTheHostOneFromMe
