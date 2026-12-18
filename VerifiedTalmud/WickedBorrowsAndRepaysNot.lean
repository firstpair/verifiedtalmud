import VerifiedTalmud.Catalog
/-! 45a:1–2. The flag says whether he has other land. He dislikes being a wicked borrower. -/
namespace Talmud.WickedBorrowsAndRepaysNot
open Catalog

def paragraph1 : List String := ["אי", "דאית", "ליה", "ארעא", "אחריתי", "עליה", "דידיה", "הדר", "אי", "דלית", "ליה", "ארעא", "אחריתי", "מאי", "נפקא", "ליה", "מינה"]
def paragraph2 : List String := ["לעולם", "דלית", "ליה", "ארעא", "אחריתי", "דאמר", "לא", "ניחא", "דליהוי", "(תהלים", "לז,", "כא)", "לוה", "רשע", "ולא", "ישלם"]

def words : List String := paragraph1 ++ paragraph2
abbrev biased3271 (otherLand : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["אי", "דאית", "ליה", "ארעא", "אחריתי", "עליה", "דידיה", "הדר"]) ∧
    (biased3271 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["לעולם", "דלית", "ליה", "ארעא", "אחריתי"]) ∧
    (biased3271 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WickedBorrowsAndRepaysNot
