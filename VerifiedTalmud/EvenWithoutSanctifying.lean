import VerifiedTalmud.Catalog
/-! 6b:24. The flag says whether the vessel sanctified it. Then it should be valid too. -/
namespace Talmud.EvenWithoutSanctifying
open Catalog

def words : List String := ["אי", "הכי", "אפילו", "לא", "קידש"]

abbrev valid2759 (sanctified : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אי", "הכי"]) ∧
    (valid2759 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["אפילו", "לא", "קידש"]) ∧
    (valid2759 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenWithoutSanctifying
