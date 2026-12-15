import VerifiedTalmud.Catalog
/-! 2b:14–16. Start with the master’s day in Beit Hillel’s original arrangement. Equal time leaves Beit Shammai’s marriage objection unresolved. Choose monetary units in which the full valuation is even. The revised arrangement replaces service with a debt. -/
namespace Talmud.AlternatingServiceAndTheHalfValueNote
open Catalog

def paragraph14 : List String := ["דתנן", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד", "דברי", "ב\"ה"]
def paragraph15 : List String := ["אמרו", "להם", "ב\"ש", "תיקנתם", "את", "רבו", "ואת", "עצמו", "לא", "תיקנתם", "לישא", "שפחה", "אינו", "יכול", "בת", "חורין", "אינו", "יכול", "יבטל", "והלא", "לא", "נברא", "העולם", "אלא", "לפריה", "ורביה", "שנאמר", "(ישעיהו", "מה,", "יח)", "לא", "תוהו", "בראה", "לשבת", "יצרה"]
def paragraph16 : List String := ["אלא", "מפני", "תיקון", "העולם", "כופין", "את", "רבו", "ועושה", "אותו", "בן", "חורין", "וכותב", "שטר", "על", "חצי", "דמיו", "וחזרו", "בית", "הלל", "להורות", "כדברי", "ב\"ש"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev serviceDays (days : Nat) := ((days+1)/2,days/2)
abbrev noteAmount (value : Nat) := value/2

theorem textualCase (d : Nat) :
    ((words.drop 7).take 11 = ["עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד", "דברי", "ב\"ה"] ∧
     (words.drop 21).take 7 = ["תיקנתם", "את", "רבו", "ואת", "עצמו", "לא", "תיקנתם"]) ∧
    ((serviceDays d).1 = (serviceDays d).2 ↔ d % 2 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold serviceDays; omega

theorem consequence (n : Nat) :
    ((words.drop 60).take 15 = ["ועושה", "אותו", "בן", "חורין", "וכותב", "שטר", "על", "חצי", "דמיו", "וחזרו", "בית", "הלל", "להורות", "כדברי", "ב\"ש"]) ∧
    (2 * noteAmount (2*n) = 2*n) := by
  refine ⟨by decide, ?_⟩
  unfold noteAmount; omega

end Talmud.AlternatingServiceAndTheHalfValueNote
