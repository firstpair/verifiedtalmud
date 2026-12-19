import VerifiedTalmud.Catalog
/-! 26b:1. Permitted in one style. Alexandrian. -/
namespace Talmud.AlexandrianStitch
open Catalog

def words : List String := ["ובאיחוי", "אלכסנדרי"]

abbrev stitch3563 : String := "Alexandrian"

theorem textualCase  :
    ((words.drop 0).take 1 = ["ובאיחוי"]) ∧
    (stitch3563 = "Alexandrian") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["אלכסנדרי"]) ∧
    (stitch3563 = "Alexandrian") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlexandrianStitch
