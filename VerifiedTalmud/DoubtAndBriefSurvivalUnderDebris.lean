import VerifiedTalmud.Catalog
/-! 85a:5–7. The first conclusion has a prefixed connective. Count that form and the two unprefixed conclusions, distinguishing the two explicit extensions. The repeated finding of life leads to the limiting instance of brief survival. The text supplies no minimum duration. -/
namespace Talmud.DoubtAndBriefSurvivalUnderDebris
open Catalog

def paragraph5 : List String := ["מי", "שנפל", "עליו", "מפולת", "וכו'", "מאי", "קאמר"]
def paragraph6 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "ספק", "הוא", "שם", "ספק", "אינו", "שם", "דאי", "איתיה", "חי", "הוא", "דמפקחין", "אלא", "אפילו", "ספק", "חי", "ספק", "מת", "מפקחין", "ולא", "מיבעיא", "ספק", "חי", "ספק", "מת", "דישראל", "אלא", "אפילו", "ספק", "כותי", "ספק", "ישראל", "מפקחין"]
def paragraph7 : List String := ["מצאוהו", "חי", "מפקחין", "מצאוהו", "חי", "פשיטא", "לא", "צריכא", "דאפי'", "לחיי", "שעה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev grants69 (p : List String) := p.count "מפקחין" + p.count "דמפקחין"

theorem textualCase  :
    ((words.drop 12).take 6 = ["ספק", "הוא", "שם", "ספק", "אינו", "שם"] ∧
     (words.drop 25).take 5 = ["ספק", "חי", "ספק", "מת", "מפקחין"] ∧
     (words.drop 39).take 5 = ["ספק", "כותי", "ספק", "ישראל", "מפקחין"]) ∧
    (grants69 paragraph6 = 3 ∧ paragraph6.count "אפילו" = 2 ∧ paragraph6.count "ספק" = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 3 = ["מצאוהו", "חי", "מפקחין"] ∧
     (words.drop 50).take 5 = ["לא", "צריכא", "דאפי'", "לחיי", "שעה"]) ∧
    (paragraph7.count "מצאוהו" = 2 ∧ grants69 paragraph7 = 1 ∧ paragraph7.reverse.take 2 = ["שעה","לחיי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubtAndBriefSurvivalUnderDebris
