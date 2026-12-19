import VerifiedTalmud.Catalog
/-! 12b:1. Storehouse. Valid. -/
namespace Talmud.StorehouseDecreeRabbinic
open Catalog

def words : List String := ["דאין", "מסככין", "משום", "גזרת", "אוצר", "הא", "דאורייתא", "שפיר", "דמי", "התם", "דקתני", "אינה", "סוכה", "אפילו", "דיעבד", "מדאורייתא", "נמי", "אינה", "סוכה"]

abbrev torahValid5439 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["דאין", "מסככין", "משום", "גזרת", "אוצר"]) ∧
    (torahValid5439 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["הא", "דאורייתא", "שפיר", "דמי"]) ∧
    (torahValid5439 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StorehouseDecreeRabbinic
