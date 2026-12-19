import VerifiedTalmud.Catalog
/-! 33b:1. Two or three. Speckled; invalid. -/
namespace Talmud.SpeckledInvalid
open Catalog

def words : List String := ["שנים", "ושלשה", "מקומות", "הוי", "מנומר", "ופסול"]

abbrev valid4410 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["שנים", "ושלשה", "מקומות"]) ∧
    (valid4410 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["הוי", "מנומר", "ופסול"]) ∧
    (valid4410 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpeckledInvalid
