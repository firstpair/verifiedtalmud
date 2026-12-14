import VerifiedTalmud.Catalog
/-! 61b:6–8. Count one for each of interest, ritual fringes and weights. The later question adds creeping animals to Rava’s three. -/
namespace Talmud.ExodusMentions
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "למה", "לי", "דכתב", "רחמנא", "יציאת", "מצרים", "ברבית", "יציאת", "מצרים", "גבי", "ציצית", "יציאת", "מצרים", "במשקלות"]
def paragraph7 : List String := ["אמר", "הקב\"ה", "אני", "הוא", "שהבחנתי", "במצרים", "בין", "טפה", "של", "בכור", "לטפה", "שאינה", "של", "בכור", "אני", "הוא", "שעתיד", "ליפרע", "ממי", "שתולה", "מעותיו", "בנכרי", "ומלוה", "אותם", "לישראל", "ברבית", "וממי", "שטומן", "משקלותיו", "במלח", "וממי", "שתולה", "קלא", "אילן", "בבגדו", "ואומר", "תכלת", "הוא"]
def paragraph8 : List String := ["רבינא", "איקלע", "לסורא", "דפרת", "א\"ל", "רב", "חנינא", "מסורא", "דפרת", "לרבינא", "יציאת", "מצרים", "דכתב", "רחמנא", "גבי", "שרצים", "למה", "לי", "א\"ל", "אמר", "הקב\"ה", "אני", "הוא", "שהבחנתי", "בין", "טפה", "של", "בכור", "לטפה", "שאינה", "של", "בכור", "אני", "עתיד", "ליפרע", "ממי", "שמערב", "קרבי", "דגים", "טמאין", "בקרבי", "דגים", "טהורין", "ומוכרן", "לישראל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 10 = ["יציאת", "מצרים", "ברבית", "יציאת", "מצרים", "גבי", "ציצית", "יציאת", "מצרים", "במשקלות"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 64).take 8 = ["יציאת", "מצרים", "דכתב", "רחמנא", "גבי", "שרצים", "למה", "לי"]) ∧
    (k = 3 → k + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExodusMentions
