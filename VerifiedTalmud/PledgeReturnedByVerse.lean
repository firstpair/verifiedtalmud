import VerifiedTalmud.Catalog
/-! 6a:6–8. The lender returns the pillow by night and the plough by day, so the forbidden taking took effect. The flags are Rava’s view that a forbidden act is ineffective and a verse that says “return”. On Abaye’s view a forbidden act takes effect anyway. There the verse says “you shall surely return the pledge”, which makes the case different; without such a verse his rule would void the taking. -/
namespace Talmud.PledgeReturnedByVerse
open Catalog

def paragraph6 : List String := ["והרי", "משכון", "דרחמנא", "אמר", "(דברים", "כד,", "י)", "לא", "תבא", "אל", "ביתו", "לעבוט", "עבוטו", "ותנן", "מחזיר", "את", "הכר", "בלילה", "ואת", "המחרישה", "ביום", "תיובתא", "דרבא"]
def paragraph7 : List String := ["אמר", "לך", "רבא", "שאני", "התם", "דאמר", "קרא", "(דברים", "כד,", "יג)", "השב", "תשיב"]
def paragraph8 : List String := ["ולאביי", "אי", "לאו", "דאמר", "רחמנא", "השב", "תשיב", "ה\"א", "איסורא", "עבד", "אי", "בעי", "ניהדר", "ואי", "בעי", "לא", "נהדר", "קמ\"ל", "(חסר", "ל\"א)"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev pledgeKept (ravaView verseSaysReturn : Bool) : Bool := !ravaView || verseSaysReturn

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 23).take 4 = ["אמר", "לך", "רבא", "שאני"]) else
  if p = «abaye» then decide ((words.drop 35).take 1 = ["ולאביי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 7 = ["מחזיר", "את", "הכר", "בלילה", "ואת", "המחרישה", "ביום"]) ∧
    (pledgeKept false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 4 = ["שאני", "התם", "דאמר", "קרא"]) ∧
    (pledgeKept true true = true ∧ pledgeKept true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PledgeReturnedByVerse
