import VerifiedTalmud.Catalog
/-! 93b:1. Yes. The middle. -/
namespace Talmud.ProfitDivided
open Catalog

def words : List String := ["השכר", "לאמצע"]

abbrev divided4638 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["השכר"]) ∧
    (divided4638 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["לאמצע"]) ∧
    (divided4638 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProfitDivided
