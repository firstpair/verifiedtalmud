import VerifiedTalmud.Catalog
/-! 26a:4–5. The first flag says the custom of the place is to write a deed, the second that the buyer stipulated money alone. Ḥizkiyya cites “Fields shall be bought with money”; where deeds are not written money acquires land whatever was said. Rav says money alone does not acquire where deeds are customary, unless the parties specified otherwise. -/
namespace Talmud.LandAcquiredByMoneyWhereDeedsAreWritten
open Catalog

def paragraph4 : List String := ["גמ׳", "בכסף", "מנלן", "אמר", "חזקיה", "אמר", "קרא", "(ירמיהו", "לב,", "מד)", "שדות", "בכסף", "יקנו", "ואימא", "עד", "דאיכא", "שטר", "דכתיב", "(ירמיהו", "לב,", "מד)", "וכתוב", "בספר", "וחתום", "אי", "כתיב", "יקנו", "לבסוף", "כדקאמרת", "השתא", "דכתיב", "יקנו", "מעיקרא", "כסף", "קני", "שטר", "ראיה", "בעלמא", "הוא"]
def paragraph5 : List String := ["אמר", "רב", "לא", "שנו", "אלא", "במקום", "שאין", "כותבין", "את", "השטר", "אבל", "במקום", "שכותבין", "את", "השטר", "לא", "קנה", "ואי", "פריש", "פריש"]

def words : List String := paragraph4 ++ paragraph5
abbrev acquiredByMoney (writingPlace stipulated : Bool) : Bool := !writingPlace || stipulated

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 3).take 2 = ["אמר", "חזקיה"]) else
  if p = «rav» then decide ((words.drop 39).take 3 = ["אמר", "רב", "לא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 3 = ["שדות", "בכסף", "יקנו"]) ∧
    (acquiredByMoney false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 7 = ["אבל", "במקום", "שכותבין", "את", "השטר", "לא", "קנה"]) ∧
    (acquiredByMoney true false = false ∧ acquiredByMoney true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandAcquiredByMoneyWhereDeedsAreWritten
