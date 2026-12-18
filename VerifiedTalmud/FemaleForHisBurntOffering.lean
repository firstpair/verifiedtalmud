import VerifiedTalmud.Catalog
/-! 19b:16. A female. His burnt offering. -/
namespace Talmud.FemaleForHisBurntOffering
open Catalog

def words : List String := ["ת\"ר", "המקדיש", "נקבה", "לעולתו"]

abbrev female3461 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ת\"ר", "המקדיש", "נקבה"]) ∧
    (female3461 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["לעולתו"]) ∧
    (female3461 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FemaleForHisBurntOffering
