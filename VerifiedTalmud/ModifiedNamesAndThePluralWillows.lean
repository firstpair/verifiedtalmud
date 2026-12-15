import VerifiedTalmud.Catalog
/-! 34a:8. Use the aligned question about a modifying term in the name. Assume an otherwise qualifying willow. Limit the inclusion to the naming issue in the objection. Do not infer a ruling on other defects. -/
namespace Talmud.ModifiedNamesAndThePluralWillows
open Catalog

def words : List String := ["ואימא", "הכי", "נמי", "ערבי", "נחל", "אמר", "רחמנא", "מכל", "מקום"]

abbrev passesName (inclusive modified : Bool) := inclusive || !modified

theorem textualCase (m : Bool) :
    ((words.drop 0).take 3 = ["ואימא", "הכי", "נמי"]) ∧
    (passesName false m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 3).take 6 = ["ערבי", "נחל", "אמר", "רחמנא", "מכל", "מקום"]) ∧
    (passesName true m ≠ passesName false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ModifiedNamesAndThePluralWillows
