import VerifiedTalmud.Catalog
/-! 127b:3. Food impurity. No. -/
namespace Talmud.FoodImpurityNotCarcass
open Catalog

def words : List String := ["גמ׳", "טומאת", "אוכלין", "אין", "טומאת", "נבלה", "לא"]

abbrev imparts2836 (kind : String) : Bool := kind == "food"

theorem textualCase  :
    ((words.drop 0).take 4 = ["גמ׳", "טומאת", "אוכלין", "אין"]) ∧
    (imparts2836 "food" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["טומאת", "נבלה", "לא"]) ∧
    (imparts2836 "carcass" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoodImpurityNotCarcass
