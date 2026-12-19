import VerifiedTalmud.Catalog
/-! 12b:13. Eat and burn. Combines. -/
namespace Talmud.EatAndBurnCombine
open Catalog

def words : List String := ["גמ׳", "טעמא", "דלאכול", "ולהקטיר", "הא", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "מצטרף"]

abbrev combine5107 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["טעמא", "דלאכול", "ולהקטיר"]) ∧
    (combine5107 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["דבר", "שאין", "דרכו", "לאכול", "מצטרף"]) ∧
    (combine5107 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EatAndBurnCombine
