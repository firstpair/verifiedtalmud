import VerifiedTalmud.Catalog
/-! 21b:14. The explanation distinguishes well-watered Babylonia from water-scarce Eretz Yisrael. Model only the dry east wind discussed here. Under the given water assumptions the favorable judgment applies to Babylonia and the adverse judgment to Eretz Yisrael. -/
namespace Talmud.AnEastWindInTwoLands
open Catalog

def words : List String := ["לא", "קשיא", "הא", "לן", "והא", "להו"]

abbrev good333 (ampleWater dryWind : Bool) := ampleWater && dryWind
abbrev harm333 (ampleWater dryWind : Bool) := !ampleWater && dryWind

theorem textualCase (w : Bool) :
    ((words.drop 0).take 6 = ["לא", "קשיא", "הא", "לן", "והא", "להו"]) ∧
    (good333 w true ≠ harm333 w true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 2).take 4 = ["הא", "לן", "והא", "להו"]) ∧
    (good333 true true = true ∧ harm333 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnEastWindInTwoLands
