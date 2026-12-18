import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2b:9–10. Let c and d be the times of cockcrow and dawn. Assume cockcrow comes first, which the dispute presupposes. Divide a day of twelve hours into a permitted part p and a forbidden part f. Twelve is a conventional count of daytime hours. -/
namespace Talmud.DawnAndCockcrow
open Catalog

def paragraph9 : List String := ["ה\"ק", "בשלמא", "לדידי", "אשכחנא", "דקא", "פלגי", "רבנן", "בין", "יממא", "לליליא", "(דתנן)", "גבי", "תענית", "צבור", "עד", "מתי", "אוכל", "ושותה", "עד", "שיעלה", "עמוד", "השחר", "דברי", "ר'", "אליעזר", "בן", "יעקב", "ר'", "שמעון", "אומר", "עד", "קרות", "הגבר", "אלא", "לדידך", "היכא", "אשכחנא", "יממא", "גופיה", "דפלגי", "ביה", "רבנן"]
def paragraph10 : List String := ["אמר", "ליה", "הוא", "עצמו", "יוכיח", "שמקצתו", "מותר", "באכילת", "חמץ", "ומקצתו", "אסור", "באכילת", "חמץ", "שפיר", "קאמר", "ליה", "ר'", "יהודה", "לר\"א", "הכי", "קאמר", "ליה", "רבי", "אליעזר", "אמינא", "לך", "אנא", "מלאכה", "דרבנן", "ואת", "אמרת", "לי", "חמץ", "דאורייתא", "דעד", "הכא", "אסר", "רחמנא", "ועד", "הכא", "שרא", "רחמנא"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 3 = ["שמעון", "אומר", "עד"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((paragraph10.drop 14).take 4 = ["קאמר", "ליה", "ר'", "יהודה"]) else
  false

theorem textualCase (c d : Nat) :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 4 = ["עד", "שיעלה", "עמוד", "השחר"] ∧
     (words.drop 30).take 3 = ["עד", "קרות", "הגבר"]) ∧
    (c < d → ¬ d ≤ c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p f : Nat) :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 47).take 8 = ["שמקצתו", "מותר", "באכילת", "חמץ", "ומקצתו", "אסור", "באכילת", "חמץ"]) ∧
    (p + f = 12 → 0 < p → f < 12)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DawnAndCockcrow
