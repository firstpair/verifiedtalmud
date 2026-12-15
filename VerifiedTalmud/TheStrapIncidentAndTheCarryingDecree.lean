import VerifiedTalmud.Catalog
/-! 23a:1. The two loads are teruma and sacred food. True denotes sacred food. The test concerns this decree alone. Hold the food fixed and compare the presence and absence of the additional burden. -/
namespace Talmud.TheStrapIncidentAndTheCarryingDecree
open Catalog

def words : List String := ["ונפסקה", "רצועה", "של", "סנדלו", "ונטלה", "והניחה", "ע\"פ", "חבית", "ונפלה", "לאויר", "החבית", "ונטמאת", "באותה", "שעה", "אמרו", "הנושא", "את", "המדרס", "נושא", "את", "התרומה", "אבל", "לא", "את", "הקדש"]

abbrev passes79 (carriesMidras sacred : Bool) := !(carriesMidras && sacred)

theorem textualCase (s : Bool) :
    ((words.drop 8).take 4 = ["ונפלה", "לאויר", "החבית", "ונטמאת"] ∧
     (words.drop 15).take 10 = ["הנושא", "את", "המדרס", "נושא", "את", "התרומה", "אבל", "לא", "את", "הקדש"]) ∧
    (passes79 true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 15).take 10 = ["הנושא", "את", "המדרס", "נושא", "את", "התרומה", "אבל", "לא", "את", "הקדש"]) ∧
    (passes79 false s ≠ passes79 true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheStrapIncidentAndTheCarryingDecree
