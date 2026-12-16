import VerifiedTalmud.Catalog
/-! 80a:1. The pair records whether the recovered animal is counted before or after atonement. Each unit denotes one offering accompanied by its own loaves. In the voluntary case both the recovered animal and the replacement require bread. No replacement was owed. Bringing it adds a voluntary offering to the original, ruling out the proposed distinction. -/
namespace Talmud.ASecondVoluntaryThanksOffering
open Catalog

def words : List String := ["אלא", "אחליפי", "תודה", "נדבה", "בין", "לפני", "כפרה", "בין", "לאחר", "כפרה", "טעונות", "לחם", "מרבה", "בתודות", "הוא"]

abbrev bread722 (foundBefore : Bool) :=
  let original := if foundBefore then (1, 0) else (0, 1)
  original.1 + 1 + original.2

theorem textualCase (b : Bool) :
    ((words.drop 4).take 8 = ["בין", "לפני", "כפרה", "בין", "לאחר", "כפרה", "טעונות", "לחם"]) ∧
    (bread722 b = 2 ∧ bread722 b = bread722 (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 12).take 3 = ["מרבה", "בתודות", "הוא"]) ∧
    (bread722 b - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ASecondVoluntaryThanksOffering
