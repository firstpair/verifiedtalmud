import VerifiedTalmud.Catalog
/-! 16b:2–5. The Gemara sets the baraita in the wall of a cave, which was always attached, like a reed growing on its own; flags: always attached, the blade is a knife. A knife is different: he does not subsume it to the wall, so it stays a detached implement whatever the first flag says. -/
namespace Talmud.FlintInTheWallOfACave
open Catalog

def paragraph2 : List String := ["תא", "שמע", "היה", "צור", "יוצא", "מן", "הכותל", "או", "שהיה", "קנה", "עולה", "מאליו", "ושחט", "בו", "שחיטתו", "פסולה"]
def paragraph3 : List String := ["הכא", "במאי", "עסקינן", "בכותל", "מערה", "דיקא", "נמי", "דקתני", "דומיא", "דקנה", "עולה", "מאליו", "ש\"מ"]
def paragraph4 : List String := ["ת\"ש", "נעץ", "סכין", "בכותל", "ושחט", "בה", "שחיטתו", "כשרה", "שאני", "סכין", "דלא", "מבטל", "ליה"]
def paragraph5 : List String := ["ת\"ש", "במחובר", "לקרקע", "שחיטתו", "כשרה", "דלמא", "פרושי", "קא", "מפרש", "לה", "מאי", "מחובר", "לקרקע", "סכין", "דלא", "מבטל", "ליה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev slaughterValid (alwaysAttached isKnife : Bool) : Bool := isKnife || !alwaysAttached

theorem textualCase  :
    ((words.drop 16).take 5 = ["הכא", "במאי", "עסקינן", "בכותל", "מערה"]) ∧
    (slaughterValid true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 37).take 5 = ["שאני", "סכין", "דלא", "מבטל", "ליה"]) ∧
    (slaughterValid a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FlintInTheWallOfACave
