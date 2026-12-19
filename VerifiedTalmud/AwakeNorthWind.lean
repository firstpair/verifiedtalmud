import VerifiedTalmud.Catalog
/-! 116a:17. Awake, north wind. The ingathering of exiles. -/
namespace Talmud.AwakeNorthWind
open Catalog

def words : List String := ["ומר", "נמי", "הכתיב", "עורי", "צפון", "[ההוא]", "בקיבוץ", "גליות", "הוא", "דכתיב"]

abbrev ingathering3626 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ומר", "נמי", "הכתיב", "עורי", "צפון"]) ∧
    (ingathering3626 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["בקיבוץ", "גליות", "הוא", "דכתיב"]) ∧
    (ingathering3626 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AwakeNorthWind
