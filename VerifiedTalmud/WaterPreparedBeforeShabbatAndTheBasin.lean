import VerifiedTalmud.Catalog
/-! 48b:3. Restrict attention to the two stated contingencies. Either spillage or exposure triggers recourse to the basin. The concluding rule disqualifies uncovered water. A spill would already require replacement independently. -/
namespace Talmud.WaterPreparedBeforeShabbatAndTheBasin
open Catalog

def words : List String := ["כמעשהו", "בחול", "כך", "מעשהו", "בשבת", "אלא", "שהיה", "ממלא", "מערב", "שבת", "חבית", "של", "זהב", "שאינה", "מקודשת", "מן", "השילוח", "ומניחה", "בלשכה", "נשפכה", "נתגלתה", "היה", "ממלא", "מן", "הכיור", "שהיין", "והמים", "מגולין", "פסולין", "לגבי", "מזבח:"]

abbrev basin113 (spilled uncovered : Bool) := spilled || uncovered

theorem textualCase (s u : Bool) :
    ((words.drop 7).take 3 = ["ממלא", "מערב", "שבת"] ∧
     (words.drop 15).take 4 = ["מן", "השילוח", "ומניחה", "בלשכה"] ∧
     (words.drop 19).take 6 = ["נשפכה", "נתגלתה", "היה", "ממלא", "מן", "הכיור"]) ∧
    (basin113 s u = false ↔ s = false ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

theorem consequence (s : Bool) :
    ((words.drop 19).take 2 = ["נשפכה", "נתגלתה"] ∧
     (words.drop 25).take 6 = ["שהיין", "והמים", "מגולין", "פסולין", "לגבי", "מזבח:"]) ∧
    (basin113 s false ≠ basin113 s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WaterPreparedBeforeShabbatAndTheBasin
