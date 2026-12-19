import VerifiedTalmud.Catalog
/-! 81a:3–4. Inherits. As collected. -/
namespace Talmud.BrotherNotBury
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "הכי", "קא", "אמינא", "אח", "אני", "יורש", "את", "אשתו", "אין", "אני", "קובר", "ואי", "משום", "כתובה", "לא", "ניתנה", "כתובה", "לגבות", "מחיים"]
def paragraph4 : List String := ["מאן", "שמעת", "ליה", "דאית", "ליה", "מדרש", "כתובה", "בית", "שמאי", "ושמעינן", "להו", "לב\"ש", "דאמרי", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]

def words : List String := paragraph3 ++ paragraph4
abbrev collected5579 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 8 = ["אח", "אני", "יורש", "את", "אשתו", "אין", "אני", "קובר"]) ∧
    (collected5579 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 5 = ["שטר", "העומד", "לגבות", "כגבוי", "דמי"]) ∧
    (collected5579 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrotherNotBury
