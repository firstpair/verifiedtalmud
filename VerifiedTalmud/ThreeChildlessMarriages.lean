import VerifiedTalmud.Catalog
/-! 65a:2–3. The number counts her earlier childless marriages; the flag says the new husband has children. After three she may marry only a man who has children. The first flag says the third marriage was childless, the second that she can say her strength declined only now. She can say so, so the earlier husbands cannot reclaim what they paid. -/
namespace Talmud.ThreeChildlessMarriages
open Catalog

def paragraph2 : List String := ["ת\"ר", "ניסת", "לראשון", "ולא", "היו", "לה", "בנים", "לשני", "ולא", "היו", "לה", "בנים", "לשלישי", "לא", "תנשא", "אלא", "למי", "שיש", "לו", "בנים", "נישאת", "למי", "שאין", "לו", "בנים", "תצא", "בלא", "כתובה"]
def paragraph3 : List String := ["איבעיא", "להו", "נישאת", "לשלישי", "ולא", "היו", "לה", "בנים", "מהו", "דליתבעוה", "הנך", "קמאי", "מי", "מצו", "אמרי", "לה", "איגלאי", "מילתא", "דאת", "הוא", "דגרמת", "או", "דלמא", "מצית", "אמרה", "להו", "השתא", "הוא", "דכחשי", "מסתברא", "מצית", "אמרה", "להו", "השתא", "הוא", "דכחשי"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayMarry (childless : Nat) (husbandHasChildren : Bool) : Bool := decide (childless < 3) || husbandHasChildren
abbrev canReclaim (thirdChildless weakened : Bool) : Bool := thirdChildless && !weakened

theorem textualCase  :
    ((words.drop 12).take 8 = ["לשלישי", "לא", "תנשא", "אלא", "למי", "שיש", "לו", "בנים"]) ∧
    (mayMarry 3 false = false ∧ mayMarry 3 true = true ∧ mayMarry 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 57).take 7 = ["מסתברא", "מצית", "אמרה", "להו", "השתא", "הוא", "דכחשי"]) ∧
    (canReclaim true true = false ∧ canReclaim false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreeChildlessMarriages
