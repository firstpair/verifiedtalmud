import VerifiedTalmud.Catalog
/-! 123a:1. The flags say whether it is used for itself and whether its function is forbidden. Yes. -/
namespace Talmud.ForbiddenUseForItsOwnSake
open Catalog

def words : List String := ["דבר", "שמלאכתו", "לאיסור", "לצורך", "גופו", "מותר"]

abbrev permitted2571 (forItself forbiddenUse : Bool) : Bool := forItself

theorem textualCase  :
    ((words.drop 0).take 3 = ["דבר", "שמלאכתו", "לאיסור"]) ∧
    (permitted2571 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["לצורך", "גופו", "מותר"]) ∧
    (permitted2571 true true = true ∧ permitted2571 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForbiddenUseForItsOwnSake
