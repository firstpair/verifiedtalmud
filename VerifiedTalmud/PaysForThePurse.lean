import VerifiedTalmud.Catalog
/-! 43a:1. Yes. The purse. -/
namespace Talmud.PaysForThePurse
open Catalog

def words : List String := ["ומשלם", "ליה", "דמי", "כיסי:"]

abbrev pays3821 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ומשלם"]) ∧
    (pays3821 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["ליה", "דמי", "כיסי:"]) ∧
    (pays3821 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaysForThePurse
