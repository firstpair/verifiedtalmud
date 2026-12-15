import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:8–9. The first flag marks that he heard the feast, the second that he was invited. Nathan was not invited to Adonijah’s feast and was hurt. The first flag marks that Isaac married Rebecca and was comforted for his mother Sarah, the second that Sarah had died. Only then does Abraham take Keturah. -/
namespace Talmud.IsaacComfortedThenAbraham
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "שיתין", "תכלי", "מטייה", "לככא", "דקל", "חבריה", "שמע", "ולא", "אכל", "אמר", "ליה", "דכתיב", "(מלכים", "א", "א,", "כו)", "ולי", "אני", "עבדך", "ולצדוק", "הכהן", "ולבניהו", "בן", "יהוידע", "ולשלמה", "עבדך", "לא", "קרא"]
def paragraph9 : List String := ["א\"ל", "את", "אמרת", "מהתם", "ואנא", "אמינא", "מהכא", "(בראשית", "כד,", "סז)", "ויבאה", "יצחק", "האהלה", "שרה", "אמו", "ויקח", "את", "רבקה", "ותהי", "לו", "לאשה", "ויאהבה", "וינחם", "יצחק", "אחרי", "אמו", "וכתיב", "בתריה", "(בראשית", "כה,", "א)", "ויוסף", "אברהם", "ויקח", "אשה", "ושמה", "קטורה"]

def words : List String := paragraph8 ++ paragraph9
abbrev hurt (heardEating invited : Bool) : Bool := heardEating && !invited
abbrev remarried (sonMarried motherDead : Bool) : Bool := sonMarried && motherDead

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 3).take 3 = ["לרבה", "בר", "מרי"]) else
  if p = «isaac» then decide ((words.drop 50).take 1 = ["יצחק"]) else
  if p = «sarah» then decide ((words.drop 52).take 1 = ["שרה"]) else
  if p = «rebecca» then decide ((words.drop 56).take 1 = ["רבקה"]) else
  if p = «abraham» then decide ((words.drop 71).take 1 = ["אברהם"]) else
  if p = «keturah» then decide ((words.drop 75).take 1 = ["קטורה"]) else
  false

theorem textualCase (h i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «isaac» = true ∧
     inPassage «sarah» = true ∧
     inPassage «rebecca» = true ∧
     inPassage «abraham» = true ∧
     inPassage «keturah» = true ∧
     (words.drop 35).take 4 = ["ולשלמה", "עבדך", "לא", "קרא"]) ∧
    (hurt h i = true ↔ h = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem consequence (m d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «isaac» = true ∧
     inPassage «sarah» = true ∧
     inPassage «rebecca» = true ∧
     inPassage «abraham» = true ∧
     inPassage «keturah» = true ∧
     (words.drop 70).take 6 = ["ויוסף", "אברהם", "ויקח", "אשה", "ושמה", "קטורה"]) ∧
    (remarried m d = true ↔ m = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.IsaacComfortedThenAbraham
