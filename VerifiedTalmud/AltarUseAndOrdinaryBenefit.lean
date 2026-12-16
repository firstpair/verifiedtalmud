import VerifiedTalmud.Catalog
/-! 57b:1. The two cited statuses each restrict use for the altar. This model isolates only the restriction invoked in the objection. For either cited status the purpose of the use changes the result. Neither ground supplies the proposed ordinary-use prohibition. -/
namespace Talmud.AltarUseAndOrdinaryBenefit
open Catalog

def words : List String := ["מוקצה", "ונעבד", "דבעלי", "חיים", "נינהו", "ואסירי", "כי", "אסירי", "לגבוה", "להדיוט", "מישרא", "שרי"]

abbrev forbidden175 (setAside worshipped altar : Bool) := (setAside || worshipped) && altar

theorem textualCase (w : Bool) :
    ((words.drop 0).take 6 = ["מוקצה", "ונעבד", "דבעלי", "חיים", "נינהו", "ואסירי"] ∧
     (words.drop 6).take 3 = ["כי", "אסירי", "לגבוה"]) ∧
    (forbidden175 true w true = true ∧ forbidden175 w true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s w : Bool) :
    ((words.drop 6).take 6 = ["כי", "אסירי", "לגבוה", "להדיוט", "מישרא", "שרי"]) ∧
    (forbidden175 s w true ≠ forbidden175 s w false ↔ s = true ∨ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.AltarUseAndOrdinaryBenefit
