import VerifiedTalmud.Catalog
/-! 88b:1. The question begins on 88a and concerns the need for a consecrated vessel. A rite outside the Temple fails the location premise of this explanation. The ram’s slaughter supplies consecration in this argument. Even conceding the location premise cannot show a need for separate vessel consecration of the oil. -/
namespace Talmud.TwoRejectedUsesOfTheQuarterLog
open Catalog

def words : List String := ["חוץ", "הוא", "ואי", "נזיר", "לחם", "נזיר", "בשחיטת", "איל", "הוא", "דקדיש"]

abbrev explains179 (inside needsConsecration : Bool) := inside && needsConsecration

theorem textualCase (n : Bool) :
    ((words.drop 0).take 2 = ["חוץ", "הוא"]) ∧
    (explains179 false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (i : Bool) :
    ((words.drop 2).take 8 = ["ואי", "נזיר", "לחם", "נזיר", "בשחיטת", "איל", "הוא", "דקדיש"]) ∧
    (explains179 i false = false ∧ explains179 true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoRejectedUsesOfTheQuarterLog
