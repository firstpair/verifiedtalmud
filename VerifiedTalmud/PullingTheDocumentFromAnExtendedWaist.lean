import VerifiedTalmud.Catalog
/-! 78a:16. In the objection he neither hands the document over nor extends his waist. Only the act of giving is in question. The answer treats her withdrawal from his deliberately extended waist as delivery. Hold independent handover absent. -/
namespace Talmud.PullingTheDocumentFromAnExtendedWaist
open Catalog

def words : List String := ["שלפתו", "נמי", "הא", "בעינא", "ונתן", "בידה", "וליכא", "לא", "צריכא", "דערק", "לה", "חרציה", "ושלפתיה"]

abbrev delivery1518 (handsOver bends pulls : Bool) := handsOver || (bends && pulls)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 7 = ["שלפתו", "נמי", "הא", "בעינא", "ונתן", "בידה", "וליכא"]) ∧
    (delivery1518 false false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 7).take 6 = ["לא", "צריכא", "דערק", "לה", "חרציה", "ושלפתיה"]) ∧
    (delivery1518 false true p ≠ delivery1518 false false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PullingTheDocumentFromAnExtendedWaist
