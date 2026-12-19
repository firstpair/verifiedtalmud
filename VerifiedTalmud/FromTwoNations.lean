import VerifiedTalmud.Catalog
/-! 77b:3–4. Included. Females permitted. -/
namespace Talmud.FromTwoNations
open Catalog

def paragraph3 : List String := ["ואיכא", "דאמרי", "אמר", "ליה", "אני", "שונה", "עמיו", "מעמיו", "להביא", "בתולה", "הבאה", "משני", "עממין", "ומעם", "שיש", "בו", "שני", "עממין", "ואת", "אמרת", "גיורת", "מכנה", "ותו", "לא"]
def paragraph4 : List String := ["ולהך", "לישנא", "בת", "מצרי", "שני", "דכשרה", "לכהונה", "מנא", "ליה", "וכי", "תימא", "דיליף", "מעמוני", "שנשא", "בת", "ישראל", "מה", "לעמוני", "שנשא", "בת", "ישראל", "שכן", "נקבות", "מותרות"]

def words : List String := paragraph3 ++ paragraph4
abbrev included4321 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 7 = ["עמיו", "מעמיו", "להביא", "בתולה", "הבאה", "משני", "עממין"]) ∧
    (included4321 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 3 = ["שכן", "נקבות", "מותרות"]) ∧
    (included4321 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromTwoNations
