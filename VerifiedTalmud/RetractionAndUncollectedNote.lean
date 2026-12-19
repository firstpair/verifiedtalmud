import VerifiedTalmud.Catalog
/-! 25a:21–22. In the preceding argument assume the husband can choose to waive. If that would restore permission, the premise of no available route would fail. The next discussion concerns death before drinking. The school of Shammai counts a collectible instrument as collected, while the school of Hillel distinguishes outstanding claims. -/
namespace Talmud.RetractionAndUncollectedNote
open Catalog

def paragraph21 : List String := ["ואי", "אמרת", "לאחר", "סתירה", "מחול", "לה", "משכחת", "לה", "דיש", "לה", "היתר", "דאי", "בעי", "מחיל", "ליה", "לקינויה", "ובעיל", "אלא", "ש\"מ", "לאחר", "סתירה", "אינו", "מחול", "שמע", "מינה"]
def paragraph22 : List String := ["מתו", "בעליהן", "עד", "שלא", "שתו", "ב\"ש", "כו'", "במאי", "קמיפלגי", "בית", "שמאי", "סברי", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]

def words : List String := paragraph21 ++ paragraph22
def context25ap20 : List String := ["אמרו", "לו", "לא", "אם", "אמרת", "בנדה", "שכן", "יש", "לה", "היתר", "תאמר", "בסוטה", "שאין", "לה", "היתר"]
def context25bp1 : List String := ["וב\"ה", "סברי", "שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי"]
def availableRoute (waiverEffective canWaive : Bool) := waiverEffective && canWaive
def held (shammai paid due : Bool) := paid || (shammai && due)

theorem textualCase (effective : Bool) :
    ((words.drop 11).take 6 = ["דאי", "בעי", "מחיל", "ליה", "לקינויה", "ובעיל"] ∧
     (words.drop 19).take 4 = ["לאחר", "סתירה", "אינו", "מחול"]) ∧
    (((context25ap20.drop 10).take 5 = ["תאמר", "בסוטה", "שאין", "לה", "היתר"] ∧ (context25bp1.drop 0).take 8 = ["וב\"ה", "סברי", "שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי"]) ∧ (availableRoute effective true = false → effective = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases effective <;> decide

theorem consequence (paid due : Bool) :
    ((words.drop 25).take 5 = ["מתו", "בעליהן", "עד", "שלא", "שתו"] ∧
     (words.drop 37).take 5 = ["שטר", "העומד", "לגבות", "כגבוי", "דמי"]) ∧
    (((context25ap20.drop 10).take 5 = ["תאמר", "בסוטה", "שאין", "לה", "היתר"] ∧ (context25bp1.drop 0).take 8 = ["וב\"ה", "סברי", "שטר", "העומד", "לגבות", "לאו", "כגבוי", "דמי"]) ∧ (held true paid due ≠ held false paid due ↔ paid = false ∧ due = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases paid <;> cases due <;> decide

end Talmud.RetractionAndUncollectedNote
