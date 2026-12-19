import VerifiedTalmud.Catalog
/-! 6b:9. Permitted. Not. -/
namespace Talmud.WaterWhiteFieldSeventh
open Catalog

def words : List String := ["ת\"ר", "מרביצין", "שדה", "לבן", "בשביעית", "אבל", "לא", "במועד"]

abbrev festival5679 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 4 = ["מרביצין", "שדה", "לבן", "בשביעית"]) ∧
    (festival5679 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["אבל", "לא", "במועד"]) ∧
    (festival5679 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterWhiteFieldSeventh
