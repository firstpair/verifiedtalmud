import VerifiedTalmud.Catalog
/-! 26b:6–7. The first flag marks that the nape was pinched, the second that the facts became known afterwards; Rav says it has already atoned. The first flag marks the bird still alive, the second that the priest diverted his attention; once pinched and no longer watched, it may have become impure, so it is buried. -/
namespace Talmud.BirdOfferingLeftUnguarded
open Catalog

def paragraph6 : List String := ["חטאת", "העוף", "הבא", "על", "הספק", "[וכו']:", "אמר", "רב", "וכיפר", "אי", "הכי", "אמאי", "תקבר"]
def paragraph7 : List String := ["לפי", "שאינה", "משתמרת", "אימת", "לא", "משתמרת", "אי", "מעיקרא", "חיה", "הויא", "אי", "לבסוף", "קמנטר", "לה"]

def words : List String := paragraph6 ++ paragraph7
abbrev atoned (pinched knownAfter : Bool) := pinched && knownAfter
abbrev unguarded (alive diverted : Bool) := !alive && diverted

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "וכיפר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 3 = ["אמר", "רב", "וכיפר"]) ∧
    (atoned true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 3 = ["לפי", "שאינה", "משתמרת"]) ∧
    (unguarded false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BirdOfferingLeftUnguarded
