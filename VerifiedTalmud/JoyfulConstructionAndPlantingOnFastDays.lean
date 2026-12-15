import VerifiedTalmud.Catalog
/-! 5b:13. Compare a wedding house with needed shelter as distinguished by the aligned explanation. The royal pleasure planting represents the joyful case. Limit the comparison to the two planting examples. -/
namespace Talmud.JoyfulConstructionAndPlantingOnFastDays
open Catalog

def words : List String := ["ותנא", "עלה", "בנין", "בנין", "של", "שמחה", "נטיעה", "נטיעה", "של", "שמחה", "איזהו", "בנין", "של", "שמחה", "זה", "הבונה", "בית", "חתנות", "לבנו", "איזו", "היא", "נטיעה", "של", "שמחה", "זה", "הנוטע", "אבורנקי", "של", "מלכים"]

inductive Project where | weddingHouse | pavilion | shelter | foodCrop deriving DecidableEq
abbrev building (p : Project) := p == .weddingHouse || p == .shelter
abbrev reduced (p : Project) := p == .weddingHouse || p == .pavilion

theorem textualCase (p : Project) :
    ((words.drop 2).take 4 = ["בנין", "בנין", "של", "שמחה"] ∧
     (words.drop 14).take 5 = ["זה", "הבונה", "בית", "חתנות", "לבנו"]) ∧
    ((building p = true ∧ reduced p = true) ↔ p = .weddingHouse) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Project) :
    ((words.drop 6).take 4 = ["נטיעה", "נטיעה", "של", "שמחה"] ∧
     (words.drop 24).take 5 = ["זה", "הנוטע", "אבורנקי", "של", "מלכים"]) ∧
    ((building p = false ∧ reduced p = true) ↔ p = .pavilion) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JoyfulConstructionAndPlantingOnFastDays
