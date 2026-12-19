import VerifiedTalmud.Catalog
/-! 24b:10. Of kind. Permitted. -/
namespace Talmud.NoAttachedKindPermitted
open Catalog

def words : List String := ["ואם", "אין", "מאותו", "המין", "במחובר", "תוך", "התחום", "מותר"]

abbrev permitted5662 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואם", "אין", "מאותו", "המין", "במחובר"]) ∧
    (permitted5662 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["תוך", "התחום", "מותר"]) ∧
    (permitted5662 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoAttachedKindPermitted
