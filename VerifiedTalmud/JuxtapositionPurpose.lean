import VerifiedTalmud.Catalog
/-! 4b:16. Asked. Why. -/
namespace Talmud.JuxtapositionPurpose
open Catalog

def words : List String := ["ואלא", "לרבנן", "הקישא", "למאי", "אתא"]

abbrev asked4514 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואלא", "לרבנן"]) ∧
    (asked4514 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["הקישא", "למאי", "אתא"]) ∧
    (asked4514 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JuxtapositionPurpose
