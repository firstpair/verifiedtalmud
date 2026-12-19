import VerifiedTalmud.Catalog
/-! 2a:2–3. The flag says whether he can hold his father’s hand. Appearance one maah. -/
namespace Talmud.WhoIsAMinorForPilgrimage
open Catalog

def paragraph2 : List String := ["איזהו", "קטן", "כל", "שאינו", "יכול", "לרכוב", "על", "כתפיו", "של", "אביו", "ולעלות", "מירושלים", "להר", "הבית", "דברי", "בית", "שמאי", "ובית", "הלל", "אומרים", "כל", "שאינו", "יכול", "לאחוז", "בידו", "של", "אביו", "ולעלות", "מירושלים", "להר", "הבית", "שנאמר", "(שמות", "כג,", "יד)", "שלש", "רגלים"]
def paragraph3 : List String := ["בית", "שמאי", "אומרים", "הראייה", "שתי", "כסף", "והחגיגה", "מעה", "כסף", "ובית", "הלל", "אומרים", "הראייה", "מעה", "כסף", "והחגיגה", "שתי", "כסף:"]

def words : List String := paragraph2 ++ paragraph3
abbrev minor4586 (canHoldHand : Bool) : Bool := !canHoldHand

theorem textualCase  :
    ((words.drop 20).take 11 = ["כל", "שאינו", "יכול", "לאחוז", "בידו", "של", "אביו", "ולעלות", "מירושלים", "להר", "הבית"]) ∧
    (minor4586 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 9 = ["ובית", "הלל", "אומרים", "הראייה", "מעה", "כסף", "והחגיגה", "שתי", "כסף:"]) ∧
    (minor4586 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoIsAMinorForPilgrimage
