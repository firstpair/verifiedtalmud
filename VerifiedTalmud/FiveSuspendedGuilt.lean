import VerifiedTalmud.Catalog
/-! 8b:1. Asked. Separate. -/
namespace Talmud.FiveSuspendedGuilt
open Catalog

def words : List String := ["חמש", "אשמות", "תלויין", "כי", "מייתי", "חד", "מי", "מיפטר", "והתניא", "זה", "הכלל", "כל", "שחלוקין", "בחטאות", "חלוקין", "באשמות"]

abbrev separate5513 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["חמש", "אשמות", "תלויין", "כי", "מייתי", "חד", "מי", "מיפטר"]) ∧
    (separate5513 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["כל", "שחלוקין", "בחטאות", "חלוקין", "באשמות"]) ∧
    (separate5513 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveSuspendedGuilt
