import VerifiedTalmud.Catalog
/-! 75a:1. Both require oil in the vessel first. Both require pouring and mixing. -/
namespace Talmud.PanOilPouringAndMixing
open Catalog

def words : List String := ["מה", "כאן", "מתן", "שמן", "בכלי", "אף", "להלן", "מתן", "שמן", "בכלי", "ומה", "להלן", "יציקה", "ובלילה", "אף", "כאן", "יציקה", "ובלילה:"]

abbrev oilInVessel4451 (shallowOrDeep : Bool) : Bool := shallowOrDeep

theorem textualCase  :
    ((words.drop 0).take 10 = ["מה", "כאן", "מתן", "שמן", "בכלי", "אף", "להלן", "מתן", "שמן", "בכלי"]) ∧
    (oilInVessel4451 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["אף", "כאן", "יציקה", "ובלילה:"]) ∧
    (oilInVessel4451 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PanOilPouringAndMixing
