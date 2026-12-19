import VerifiedTalmud.Catalog
/-! 48b:5. It. Needed. -/
namespace Talmud.WhyItNeeded
open Catalog

def words : List String := ["אלא", "אותו", "למה", "לי"]

abbrev asked4709 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אלא", "אותו"]) ∧
    (asked4709 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["למה", "לי"]) ∧
    (asked4709 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyItNeeded
