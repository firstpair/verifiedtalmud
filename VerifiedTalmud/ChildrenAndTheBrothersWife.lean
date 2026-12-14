import VerifiedTalmud.Catalog
/-! 55a:11–12. The first flag says she has children, the second that her husband has died. The Torah permits her after his death only when she has no children, and the inference forbids her when she has them. The challenge proposes that a widow with children is permitted to everyone and to the brother as well. The two readings differ exactly for a widow with children after her husband’s death. -/
namespace Talmud.ChildrenAndTheBrothersWife
open Catalog

def paragraph11 : List String := ["יש", "לה", "בנים", "לאחר", "מיתת", "בעלה", "לא", "צריכא", "קרא", "מדאמר", "רחמנא", "שאין", "לה", "בנים", "מותרת", "הא", "יש", "לה", "בנים", "אסורה"]
def paragraph12 : List String := ["ודלמא", "אין", "לה", "בנים", "אסורה", "לעלמא", "ושריא", "ליבם", "יש", "לה", "בנים", "שריא", "לעלמא", "ושריא", "ליבם", "אי", "נמי", "אין", "לה", "בנים", "מצוה", "יש", "לה", "בנים", "רשות"]

def words : List String := paragraph11 ++ paragraph12
abbrev permittedToBrother (hasChildren afterDeath : Bool) := afterDeath && !hasChildren
abbrev permittedAlt (_hasChildren afterDeath : Bool) := afterDeath

theorem textualCase (c d : Bool) :
    ((words.drop 9).take 11 = ["מדאמר", "רחמנא", "שאין", "לה", "בנים", "מותרת", "הא", "יש", "לה", "בנים", "אסורה"]) ∧
    (permittedToBrother c d = true ↔ d = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (c d : Bool) :
    ((words.drop 28).take 7 = ["יש", "לה", "בנים", "שריא", "לעלמא", "ושריא", "ליבם"]) ∧
    ((permittedAlt c d != permittedToBrother c d) = true ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.ChildrenAndTheBrothersWife
