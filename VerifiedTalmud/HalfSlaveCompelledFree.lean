import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoVersionsOfThePaschalGroup
/-! 13a:4–5. Alternate days. Master compelled. -/
namespace Talmud.HalfSlaveCompelledFree
open Catalog

def paragraph4 : List String := ["מיתיבי", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד", "דברי", "בית", "הלל", "בית", "שמאי", "אומרים", "תקנתם", "את", "רבו", "את", "עצמו", "לא", "תקנתם", "לישא", "שפחה", "אינו", "יכול", "לישא", "בת", "חורין", "אינו", "יכול", "יבטל", "והלא", "לא", "נברא", "העולם", "אלא", "לפריה", "ורביה", "שנאמר", "(ישעיהו", "מה,", "יח)", "לא", "תהו", "בראה", "לשבת", "יצרה"]
def paragraph5 : List String := ["אלא", "כופין", "את", "רבו", "ועושין", "אותו", "בן", "חורין", "וכותבין", "שטר", "על", "חצי", "דמיו", "וחזרו", "ב\"ה", "להורות", "כדברי", "ב\"ש"]

def words : List String := paragraph4 ++ paragraph5
abbrev freed4588 : Bool := true

abbrev parallelWords := (words.drop 1).take 21

theorem textualCase  :
    ((words.drop 7).take 9 = ["עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד"] ∧
     parallelWords = ((Talmud.TwoVersionsOfThePaschalGroup.paragraph18).drop 9).take 21) ∧
    (freed4588 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 8 = ["אלא", "כופין", "את", "רבו", "ועושין", "אותו", "בן", "חורין"]) ∧
    (freed4588 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfSlaveCompelledFree
