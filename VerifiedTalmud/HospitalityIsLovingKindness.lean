import VerifiedTalmud.Catalog
/-! 127b:1. The flag says whether it is hospitality. In those. -/
namespace Talmud.HospitalityIsLovingKindness
open Catalog

def words : List String := ["הני", "נמי", "(בגמילות", "חסדים", "שייכי", "ל\"א", "הני)", "בהני", "שייכי"]

abbrev included3189 (hospitality : Bool) : Bool := hospitality

theorem textualCase  :
    ((words.drop 0).take 2 = ["הני", "נמי"]) ∧
    (included3189 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["בהני", "שייכי"]) ∧
    (included3189 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HospitalityIsLovingKindness
