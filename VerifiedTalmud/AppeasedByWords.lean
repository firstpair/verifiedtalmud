import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 86b:5–6. Two doubts: whether the friend will be appeased at all and whether words will be enough. The saying is cited in the name of Rabba bar Mari; Rabbi Yitzḥak, who reports it, is left unnamed. He is appeased by words, it is counted to him as a favour, and it is as if he had offered bulls. -/
namespace Talmud.AppeasedByWords
open Catalog

def paragraph5 : List String := ["אמר", "ר'", "יצחק", "אמרי", "במערבא", "משמיה", "דרבה", "בר", "מרי", "בא", "וראה", "שלא", "כמדת", "הקדוש", "ברוך", "הוא", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "מקניט", "את", "חבירו", "בדברים", "ספק", "מתפייס", "הימנו", "ספק", "אין", "מתפייס", "הימנו", "וא\"ת", "מתפייס", "הימנו", "ספק", "מתפייס", "בדברים", "ספק", "אין", "מתפייס", "בדברים"]
def paragraph6 : List String := ["אבל", "הקב\"ה", "אדם", "עובר", "עבירה", "בסתר", "מתפייס", "ממנו", "בדברים", "שנאמר", "(הושע", "יד,", "ג)", "קחו", "עמכם", "דברים", "ושובו", "אל", "ה'", "ולא", "עוד", "אלא", "שמחזיק", "לו", "טובה", "שנאמר", "וקח", "טוב", "ולא", "עוד", "אלא", "שמעלה", "עליו", "הכתוב", "כאילו", "הקריב", "פרים", "שנאמר", "(הושע", "יד,", "ג)", "ונשלמה", "פרים", "שפתינו", "שמא", "תאמר", "פרי", "חובה", "ת\"ל", "(הושע", "יד,", "ה)", "ארפא", "משובתם", "אוהבם", "נדבה"]

def words : List String := paragraph5 ++ paragraph6
abbrev reconciled (appeased byWords : Bool) := appeased && byWords

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-mari» then decide ((words.drop 6).take 3 = ["דרבה", "בר", "מרי"]) else
  false

theorem textualCase (a w : Bool) :
    (inPassage «rabbah-b-mari» = true ∧
     (words.drop 36).take 7 = ["ספק", "מתפייס", "בדברים", "ספק", "אין", "מתפייס", "בדברים"]) ∧
    (reconciled a w = true ↔ a = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbah-b-mari» = true ∧
     (words.drop 74).take 6 = ["שמעלה", "עליו", "הכתוב", "כאילו", "הקריב", "פרים"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AppeasedByWords
