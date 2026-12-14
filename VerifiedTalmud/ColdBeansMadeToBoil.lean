import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 68a:3–5. The first flag records that it first improved the food; the second follows Rabbi Shimon. On Ulla’s account, if it spoiled the food from the start, all permit. The beans were cold and the vinegar was boiled with them, so it is as if it improved them first; then it is forbidden. -/
namespace Talmud.ColdBeansMadeToBoil
open Catalog

def paragraph3 : List String := ["אמר", "עולא", "מחלוקת", "שהשביח", "ולבסוף", "פגם", "אבל", "פגם", "מעיקרא", "דברי", "הכל", "מותר"]
def paragraph4 : List String := ["איתיביה", "רב", "חגא", "לעולא", "יין", "שנפל", "לתוך", "עדשים", "וחומץ", "שנפל", "לתוך", "גריסין", "אסור", "ור\"ש", "מתיר", "והא", "הכא", "דפגם", "מעיקרא", "הוא", "ופליגי"]
def paragraph5 : List String := ["אמר", "עולא", "חגא", "לא", "מידע", "ידע", "מאי", "קאמרי", "רבנן", "תיובתא", "קא", "מותיב", "הכא", "במאי", "עסקינן", "כגון", "שנפל", "לתוך", "גריסין", "צוננין", "והרתיחם", "נעשה", "כמי", "שהשביח", "ולבסוף", "פגם", "ואסור"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev forbidden (improvedFirst shimonView : Bool) := improvedFirst || !shimonView

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["אמר", "עולא", "מחלוקת"]) else
  if p = «rav-haga» then decide ((words.drop 12).take 4 = ["איתיביה", "רב", "חגא", "לעולא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-haga» = true ∧
     (words.drop 2).take 10 = ["מחלוקת", "שהשביח", "ולבסוף", "פגם", "אבל", "פגם", "מעיקרא", "דברי", "הכל", "מותר"]) ∧
    (forbidden true s = true ∧ forbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-haga» = true ∧
     (words.drop 54).take 6 = ["נעשה", "כמי", "שהשביח", "ולבסוף", "פגם", "ואסור"]) ∧
    (forbidden true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ColdBeansMadeToBoil
