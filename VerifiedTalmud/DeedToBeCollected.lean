import VerifiedTalmud.Catalog
/-! 38b:13–14. As if collected. They collect without drinking. -/
namespace Talmud.DeedToBeCollected
open Catalog

def paragraph13 : List String := ["קסברי", "ב\"ש", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]
def paragraph14 : List String := ["ומנא", "תימרא", "דתנן", "מתו", "בעליהן", "עד", "שלא", "שתו", "ב\"ש", "אומרים", "נוטלות", "כתובתן", "ואינן", "שותות", "וב\"ה", "אומרים", "או", "שותות", "או", "לא", "נוטלות", "כתובתן"]

def words : List String := paragraph13 ++ paragraph14
abbrev collected3552 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["קסברי", "ב\"ש", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]) ∧
    (collected3552 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["ב\"ש", "אומרים", "נוטלות", "כתובתן", "ואינן", "שותות"]) ∧
    (collected3552 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeedToBeCollected
