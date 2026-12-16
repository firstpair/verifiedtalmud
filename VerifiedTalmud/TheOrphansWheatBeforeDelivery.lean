import VerifiedTalmud.Catalog
/-! 52b:1. The objection on 52a considers ownership passing before delivery. The model isolates the circumstances of the seller’s proposed disclaimer after a fire. Compare immediate acquisition on payment with acquisition on delivery. This addresses the incentive in the objection, without asserting that every seller would fail to intervene. -/
namespace Talmud.TheOrphansWheatBeforeDelivery
open Catalog

def words : List String := ["דאתו", "למימר", "להו", "נשרפו", "חיטכם", "בעלייה"]

abbrev exposed612 (paid acquired delivered : Bool) := paid && acquired && !delivered

theorem textualCase (a d : Bool) :
    ((words.drop 0).take 6 = ["דאתו", "למימר", "להו", "נשרפו", "חיטכם", "בעלייה"]) ∧
    (exposed612 true a d = true ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (p d : Bool) :
    ((words.drop 0).take 6 = ["דאתו", "למימר", "להו", "נשרפו", "חיטכם", "בעלייה"]) ∧
    (exposed612 p p d ≠ exposed612 p d d ↔ p = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.TheOrphansWheatBeforeDelivery
