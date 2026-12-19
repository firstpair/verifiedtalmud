import VerifiedTalmud.Catalog
/-! 47a:1. Separate. Separate. -/
namespace Talmud.RecognizeVersusFaces
open Catalog

def words : List String := ["יכיר", "לחוד", "והכרת", "פנים", "לחוד"]

abbrev distinct3882 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["יכיר", "לחוד"]) ∧
    (distinct3882 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["והכרת", "פנים", "לחוד"]) ∧
    (distinct3882 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecognizeVersusFaces
