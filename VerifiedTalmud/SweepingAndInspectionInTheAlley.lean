import VerifiedTalmud.Catalog
/-! 56a:22–23. The two proposals rest on different acts. The stated testimony confirms sweeping and expressly denies inspection. Compare the two factual tests alone without deciding which presumption governs. -/
namespace Talmud.SweepingAndInspectionInTheAlley
open Catalog

def paragraph22 : List String := ["גמ׳", "איבעיא", "להו", "עד", "שעת", "כבוד", "חזקתו", "בדוק", "או", "דלמא", "חזקתו", "מתכבד"]
def paragraph23 : List String := ["ומאי", "נפקא", "מינה", "דאמר", "כביד", "ולא", "בדיק", "אי", "אמרת", "חזקתו", "בדוק", "הא", "לא", "בדק", "אי", "אמרת", "חזקתו", "מתכבד", "הא", "מתכבד"]

def words : List String := paragraph22 ++ paragraph23
abbrev supported109 (requiresInspection swept inspected : Bool) := if requiresInspection then inspected else swept

theorem textualCase (r : Bool) :
    ((words.drop 6).take 6 = ["חזקתו", "בדוק", "או", "דלמא", "חזקתו", "מתכבד"] ∧
     (words.drop 15).take 4 = ["דאמר", "כביד", "ולא", "בדיק"]) ∧
    (supported109 r true false = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s i : Bool) :
    ((words.drop 19).take 7 = ["אי", "אמרת", "חזקתו", "בדוק", "הא", "לא", "בדק"] ∧
     (words.drop 26).take 6 = ["אי", "אמרת", "חזקתו", "מתכבד", "הא", "מתכבד"]) ∧
    (supported109 true s i = supported109 false s i ↔ s = i) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.SweepingAndInspectionInTheAlley
