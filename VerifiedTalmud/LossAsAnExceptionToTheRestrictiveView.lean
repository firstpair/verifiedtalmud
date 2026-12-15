import VerifiedTalmud.Catalog
/-! 27b:13. Record the stated legal distinction about self-help in the abstract dispute. The loss flag concerns loss from delay. Hold the remaining circumstances of the dispute constant. This comparison concerns the two positions alone. -/
namespace Talmud.LossAsAnExceptionToTheRestrictiveView
open Catalog

def words : List String := ["א\"ל", "מאה", "פנדי", "בפנדא", "למחייה", "אפילו", "למ\"ד", "לא", "עביד", "איניש", "דינא", "לנפשיה", "במקום", "פסידא", "עביד", "איניש", "דינא", "לנפשיה"]

abbrev permitted75 (general loss : Bool) := general || loss

theorem textualCase (g : Bool) :
    ((words.drop 5).take 13 = ["אפילו", "למ\"ד", "לא", "עביד", "איניש", "דינא", "לנפשיה", "במקום", "פסידא", "עביד", "איניש", "דינא", "לנפשיה"]) ∧
    (permitted75 g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (l : Bool) :
    ((words.drop 12).take 6 = ["במקום", "פסידא", "עביד", "איניש", "דינא", "לנפשיה"]) ∧
    ((permitted75 true l ≠ permitted75 false l) ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LossAsAnExceptionToTheRestrictiveView
