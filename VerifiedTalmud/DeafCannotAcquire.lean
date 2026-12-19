import VerifiedTalmud.Catalog
/-! 68a:1–2. Asked. Not an acquirer. -/
namespace Talmud.DeafCannotAcquire
open Catalog

def paragraph1 : List String := ["דהא", "קניה", "בהויה", "ואי", "בת", "ישראל", "לכהן", "היא", "לא", "מאכיל", "לה", "משום", "דעולא:"]
def paragraph2 : List String := ["והחרש:", "אי", "בת", "כהן", "לישראל", "היא", "פסיל", "לה", "דהא", "קניה", "בתקנתא", "דרבנן", "ואי", "בת", "ישראל", "לכהן", "היא", "לא", "מאכיל", "קנין", "כספו", "אמר", "רחמנא", "והאי", "לאו", "בר", "קנין", "הוא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev feeds4805 : Bool := false

theorem textualCase  :
    ((words.drop 13).take 1 = ["והחרש:"]) ∧
    (feeds4805 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 9 = ["קנין", "כספו", "אמר", "רחמנא", "והאי", "לאו", "בר", "קנין", "הוא:"]) ∧
    (feeds4805 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafCannotAcquire
