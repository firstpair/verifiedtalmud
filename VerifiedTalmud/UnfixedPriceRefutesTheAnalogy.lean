import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:24–25. The first flag marks sources with no fixed value; the second marks a guilt offering, which has a fixed value of two silver shekels. Offering codes: 0 sin offering, 1 guilt offering. The word “it” limits blood on the upper altar to the sin offering. -/
namespace Talmud.UnfixedPriceRefutesTheAnalogy
open Catalog

def paragraph24 : List String := ["א\"ל", "רבא", "מפרזקיא", "לרב", "אשי", "ולפרוך", "מה", "להצד", "השוה", "שבהן", "שכן", "אין", "להן", "קצבה", "תאמר", "באשם", "שיש", "לו", "קצבה"]
def paragraph25 : List String := ["אלא", "היינו", "טעמא", "דרבי", "אליעזר", "דאמר", "קרא", "(ויקרא", "ו,", "יט)", "הכהן", "המחטא", "אותה", "אותה", "דמה", "למעלה", "ואין", "דמו", "של", "אחר", "למעלה"]

def words : List String := paragraph24 ++ paragraph25
abbrev analogyHolds (sourcesUnpriced targetPriced : Bool) : Bool := !(sourcesUnpriced && targetPriced)
abbrev bloodAbove (offering : Nat) : Bool := offering == 0

def inPassage (p : Person) : Bool :=
  if p = «rava-of-parzika» then decide ((words.drop 2).take 1 = ["מפרזקיא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 1 = ["אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 9 = ["שכן", "אין", "להן", "קצבה", "תאמר", "באשם", "שיש", "לו", "קצבה"]) ∧
    (analogyHolds true p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 8 = ["אותה", "דמה", "למעלה", "ואין", "דמו", "של", "אחר", "למעלה"]) ∧
    (bloodAbove 0 = true ∧ bloodAbove 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnfixedPriceRefutesTheAnalogy
