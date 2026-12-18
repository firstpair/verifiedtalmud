import VerifiedTalmud.Catalog
/-! 14a:6. The flag says whether he dismantles the roof. When he dismantles it. -/
namespace Talmud.HandlesForDismantling
open Catalog

def words : List String := ["אלא", "הכא", "למאי", "חזיא", "חזיא", "לכי", "סתר", "למנקט", "להו", "בגילייהו"]

abbrev useful3037 (dismantle : Bool) : Bool := dismantle

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "הכא", "למאי", "חזיא"]) ∧
    (useful3037 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["חזיא", "לכי", "סתר", "למנקט", "להו", "בגילייהו"]) ∧
    (useful3037 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandlesForDismantling
