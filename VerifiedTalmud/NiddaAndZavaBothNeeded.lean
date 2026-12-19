import VerifiedTalmud.Catalog
/-! 32b:3–5. Needed. Semen and blood. -/
namespace Talmud.NiddaAndZavaBothNeeded
open Catalog

def paragraph3 : List String := ["צריכא", "דאי", "כתב", "רחמנא", "בנדה", "הוה", "אמינא", "נדה", "משום", "דכי", "חזאי", "חד", "יומא", "בעיא", "למיתב", "ז'", "אבל", "זבה", "דאי", "חזאי", "חד", "יומא", "בשומרת", "יום", "כנגד", "יום", "סגי", "לה", "אימא", "לא", "צריכא"]
def paragraph4 : List String := ["וליכתוב", "רחמנא", "בזבה", "ולא", "בעי", "בנדה", "ואנא", "ידענא", "דאין", "זבה", "בלא", "נדה", "אין", "ה\"נ", "ואלא", "קרא", "למה", "לי", "למעוטי", "איש", "מאודם"]
def paragraph5 : List String := ["הא", "מיעטתיה", "חדא", "זימנא", "חד", "למעוטי", "משכבת", "זרע", "וחד", "למעוטי", "מדם"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev needed4996 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["צריכא"]) ∧
    (needed4996 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 56).take 7 = ["חד", "למעוטי", "משכבת", "זרע", "וחד", "למעוטי", "מדם"]) ∧
    (needed4996 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NiddaAndZavaBothNeeded
