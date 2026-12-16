import VerifiedTalmud.Catalog
/-! 72b:1. With the field consecrated, retaining the soil that nourishes the trees prevents that soil from being counted as consecrated. The next paragraph distinguishes Rabbi Shimon’s own reservation of land from the Rabbis’ premise he grants for argument. The rationale works under the latter assumption. -/
namespace Talmud.ThePremiseOfTheConsecratedSoil
open Catalog

def words : List String := ["ואלא", "קשיא", "הואיל", "ויונקין", "משדה", "הקדש"]

abbrev ground483 (fieldDedicated retained : Bool) := fieldDedicated && !retained

theorem textualCase (r : Bool) :
    ((words.drop 0).take 2 = ["ואלא", "קשיא"]) ∧
    (ground483 true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 2).take 4 = ["הואיל", "ויונקין", "משדה", "הקדש"]) ∧
    (ground483 true true = false ∧ ground483 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePremiseOfTheConsecratedSoil
