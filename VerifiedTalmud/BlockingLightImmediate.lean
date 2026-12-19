import VerifiedTalmud.Catalog
/-! 60a:1. Immediate. Not silent. -/
namespace Talmud.BlockingLightImmediate
open Catalog

def words : List String := ["ולסתום", "לאלתר", "הוי", "חזקה", "שאין", "אדם", "עשוי", "שסותמים", "אורו", "בפניו", "ושותק:"]

abbrev presumption5334 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולסתום", "לאלתר", "הוי", "חזקה"]) ∧
    (presumption5334 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["שאין", "אדם", "עשוי", "שסותמים", "אורו", "בפניו", "ושותק:"]) ∧
    (presumption5334 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlockingLightImmediate
