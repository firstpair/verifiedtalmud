import VerifiedTalmud.Catalog
/-! 87b:1–6. Asked. Either. -/
namespace Talmud.ReceivedOrThrewUnfit
open Catalog

def paragraph1 : List String := ["שקיבלו", "פסולין", "וזרקו", "את", "דמו", "מאי", "לאו", "שקיבלו", "פסולין", "וזרקו", "פסולין"]
def paragraph2 : List String := ["לא", "שקיבלו", "פסולין", "א\"נ", "שזרקו", "פסולין"]
def paragraph3 : List String := ["אויר", "מזבח", "כמזבח", "דמי", "או", "לא", "ת\"ש", "כשם", "שהמזבח", "מקדש", "כך", "כבש", "מקדש"]
def paragraph4 : List String := ["ואי", "אמרת", "אויר", "מזבח", "לאו", "כמזבח", "דמי", "אויר", "כבש", "נמי", "לאו", "ככבש", "דמי", "היכי", "מסיק", "ליה", "מכבש", "למזבח", "הוה", "ליה", "ירוד"]
def paragraph5 : List String := ["דנגד", "ליה", "והא", "אויר", "יש", "בין", "כבש", "למזבח", "רובו", "לכבש", "ככבש", "רובו", "למזבח", "כמזבח"]
def paragraph6 : List String := ["תיפשוט", "מהא", "הא", "דבעי", "רמי", "בר", "חמא", "יש", "חיבור", "לעולין", "או", "לא", "תיפשוט", "דיש", "חיבור", "הא", "לא", "קשיא", "תיפשוט"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev either5497 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 6 = ["מאי", "לאו", "שקיבלו", "פסולין", "וזרקו", "פסולין"]) ∧
    (either5497 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["לא", "שקיבלו", "פסולין", "א\"נ", "שזרקו", "פסולין"]) ∧
    (either5497 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReceivedOrThrewUnfit
