import VerifiedTalmud.Catalog
/-! 75b:1. Tzavta calls for cleansing and flax for an interval of disuse. The material fixes this part of the answer. The second field records the extra action independently of which material is used. -/
namespace Talmud.PlaitingMaterialAndKnots
open Catalog

def words : List String := ["דצבתא", "לנגבן", "דכיתנא", "מישנן", "ואי", "אית", "בהו", "קיטרי", "שרי", "להו"]

abbrev treatment525 (flax knots : Bool) := (if flax then "leave dormant" else "cleanse",knots)

theorem textualCase (k : Bool) :
    ((words.drop 0).take 4 = ["דצבתא", "לנגבן", "דכיתנא", "מישנן"]) ∧
    ((treatment525 false k).1 = "cleanse" ∧ (treatment525 true k).1 = "leave dormant") := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (f k : Bool) :
    ((words.drop 4).take 6 = ["ואי", "אית", "בהו", "קיטרי", "שרי", "להו"]) ∧
    ((treatment525 f k).2 = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases k <;> decide

end Talmud.PlaitingMaterialAndKnots
