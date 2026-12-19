import VerifiedTalmud.Catalog
/-! 56b:1–2. Not hole. Asked. -/
namespace Talmud.PresumedCheckedOrSwept
open Catalog

def paragraph1 : List String := ["אי", "נמי", "דאשתכח", "בגומא", "אי", "אמרת", "חזקתו", "בדוק", "מאן", "דבדק", "בגומא", "נמי", "בדיק", "אי", "אמרת", "חזקתו", "מתכבד", "גומא", "לא", "מתכבדא"]
def paragraph2 : List String := ["וכן", "הכתם", "וכו'", "איבעיא", "להו", "עד", "שעת", "כבוס", "חזקתו", "בדוק", "או", "דלמא", "חזקתו", "מתכבס"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved5471 : Bool := false

theorem textualCase  :
    ((words.drop 13).take 7 = ["אי", "אמרת", "חזקתו", "מתכבד", "גומא", "לא", "מתכבדא"]) ∧
    (resolved5471 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 9 = ["עד", "שעת", "כבוס", "חזקתו", "בדוק", "או", "דלמא", "חזקתו", "מתכבס"]) ∧
    (resolved5471 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumedCheckedOrSwept
