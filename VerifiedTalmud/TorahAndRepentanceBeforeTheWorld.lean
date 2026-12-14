import VerifiedTalmud.Catalog
/-! 39b:5–6. “The Lord made me as the beginning of His way”. The first flag is being among the things created first; the second that a verse shows it. “Before the mountains were brought forth… You turn man to contrition”; without a verse nothing is listed. -/
namespace Talmud.TorahAndRepentanceBeforeTheWorld
open Catalog

def paragraph5 : List String := ["תורה", "דכתיב", "(משלי", "ח,", "כב)", "ה'", "קנני", "ראשית", "דרכו", "וגו'"]
def paragraph6 : List String := ["תשובה", "דכתיב", "(תהלים", "צ,", "ב)", "בטרם", "הרים", "יולדו", "ותחולל", "וגו'", "(תהלים", "צ,", "ג)", "תשב", "אנוש", "עד", "דכא", "וגו'"]

def words : List String := paragraph5 ++ paragraph6
abbrev beforeWorld (listed hasVerse : Bool) := listed && hasVerse

theorem textualCase (v : Bool) :
    ((words.drop 5).take 4 = ["ה'", "קנני", "ראשית", "דרכו"]) ∧
    (beforeWorld true true = true ∧ beforeWorld false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (l : Bool) :
    ((words.drop 15).take 3 = ["בטרם", "הרים", "יולדו"]) ∧
    (beforeWorld l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TorahAndRepentanceBeforeTheWorld
