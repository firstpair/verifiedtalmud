import VerifiedTalmud.Catalog
/-! 54a:1. No possession. Itself. -/
namespace Talmud.TurnipsInCracks
open Catalog

def words : List String := ["דשדא", "ליפתא", "בי", "פילי", "דארעא", "דגר", "לא", "הוי", "חזקה", "מאי", "טעמא", "בעידנא", "דשדא", "לא", "הוי", "שבחא", "השתא", "דקא", "שבח", "ממילא", "קא", "שבח"]

abbrev possession4162 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 9 = ["דשדא", "ליפתא", "בי", "פילי", "דארעא", "דגר", "לא", "הוי", "חזקה"]) ∧
    (possession4162 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["השתא", "דקא", "שבח", "ממילא", "קא", "שבח"]) ∧
    (possession4162 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TurnipsInCracks
