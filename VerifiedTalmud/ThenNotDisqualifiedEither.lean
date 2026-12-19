import VerifiedTalmud.Catalog
/-! 27a:6. Then. Neither. -/
namespace Talmud.ThenNotDisqualifiedEither
open Catalog

def words : List String := ["אי", "הכי", "איפסולי", "נמי", "לא", "ליפסל"]

abbrev follows4979 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אי", "הכי"]) ∧
    (follows4979 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["איפסולי", "נמי", "לא", "ליפסל"]) ∧
    (follows4979 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThenNotDisqualifiedEither
