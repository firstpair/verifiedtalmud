import VerifiedTalmud.Catalog
/-! 13b:1. The flag says whether its origin is one like its remnants. Its remnants. -/
namespace Talmud.BeginningLikeRemnants
open Catalog

def words : List String := ["אלא", "אימא", "עד", "שתהא", "תחלתו", "כשיריו", "אחד"]

abbrev unfit3374 (oneOrigin : Bool) : Bool := oneOrigin

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלא", "אימא", "עד", "שתהא", "תחלתו"]) ∧
    (unfit3374 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["כשיריו", "אחד"]) ∧
    (unfit3374 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeginningLikeRemnants
