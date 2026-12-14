import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 105a:9–11. The number counts the hairs he left. No hair is left, yet the commandment to shave the last two was not done. Ravina, whom Rav Aḥa of Difti addresses, is not modeled. -/
namespace Talmud.TwoHairsOfTheNazirite
open Catalog

def paragraph9 : List String := ["ואמר", "רבא", "הרי", "אמרו", "נזיר", "שגילח", "ושייר", "שתי", "שערות", "לא", "עשה", "ולא", "כלום", "בעי", "רבא", "גילח", "אחת", "ונשרה", "אחת", "מהו", "אמר", "ליה", "רב", "אחא", "מדיפתי", "לרבינא", "נזיר", "שגילח", "אחת", "אחת", "קא", "מבעיא", "ליה", "לרבא"]
def paragraph10 : List String := ["אמר", "ליה", "לא", "צריכא", "כגון", "שנשר", "אחת", "מהן", "וגילח", "אחת", "מי", "אמרינן", "השתא", "מיהת", "הא", "ליכא", "שיעור", "או", "דלמא", "הא", "לאו", "גילוח", "הוא", "דמעיקרא", "הא", "שייר", "שתי", "שערות", "והשתא", "כי", "גילח", "לא", "הוי", "ב'", "שערות"]
def paragraph11 : List String := ["הדר", "פשטה", "שער", "אין", "כאן", "גילוח", "אין", "כאן", "אי", "שער", "אין", "כאן", "גילוח", "יש", "כאן", "הכי", "קאמר", "אע\"פ", "ששער", "אין", "כאן", "מצות", "גילוח", "אין", "כאן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev shaved (remaining : Nat) : Bool := decide (remaining < 2)
abbrev hairLeft (fell cut : Nat) : Nat := 2 - fell - cut
abbrev commandment (cut : Nat) : Bool := decide (cut = 2)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 22).take 3 = ["רב", "אחא", "מדיפתי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 4).take 9 = ["נזיר", "שגילח", "ושייר", "שתי", "שערות", "לא", "עשה", "ולא", "כלום"]) ∧
    (shaved 2 = false ∧ shaved 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 71).take 6 = ["שער", "אין", "כאן", "גילוח", "אין", "כאן"]) ∧
    (hairLeft 1 1 = 0 ∧ commandment 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoHairsOfTheNazirite
