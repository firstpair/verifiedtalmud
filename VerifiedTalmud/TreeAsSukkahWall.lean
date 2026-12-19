import VerifiedTalmud.Catalog
/-! 154b:12–14. Climb. Stands without tree. -/
namespace Talmud.TreeAsSukkahWall
open Catalog

def paragraph12 : List String := ["איתיביה", "שתים", "בידי", "אדם", "ואחת", "באילן", "כשרה", "ואין", "עולין", "לה", "ביו\"ט", "מאי", "לאו", "דחק", "ביה", "באילן", "דהוו", "להו", "צדדין", "וצדדין", "אסורין"]
def paragraph13 : List String := ["לא", "דכפייה", "לאילן", "ואנח", "סיכוך", "עילויה", "דקמשמש", "באילן", "א\"ה", "אימא", "סיפא", "שלש", "בידי", "אדם", "ואחת", "באילן", "כשרה", "ועולין", "לה", "ביו\"ט", "ואי", "דכפייה", "לאילן", "אמאי", "עולין", "לה", "ביו\"ט"]
def paragraph14 : List String := ["ואלא", "מאי", "צדדין", "אסורין", "סוף", "סוף", "אמאי", "עולין", "לה", "בי\"ט", "אלא", "התם", "בגואזא", "פרסכנא", "דאילן", "גופיה", "דופן", "בעלמא", "הוא", "דשוויה", "דיקא", "נמי", "דקתני", "זה", "הכלל", "כל", "אילו", "שינטל", "האילן", "ויכולה", "לעמוד", "עולין", "לה", "ביו\"ט", "ש\"מ"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev climb5083 : Bool := true

theorem textualCase  :
    ((words.drop 32).take 9 = ["שלש", "בידי", "אדם", "ואחת", "באילן", "כשרה", "ועולין", "לה", "ביו\"ט"]) ∧
    (climb5083 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 73).take 9 = ["כל", "אילו", "שינטל", "האילן", "ויכולה", "לעמוד", "עולין", "לה", "ביו\"ט"]) ∧
    (climb5083 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreeAsSukkahWall
