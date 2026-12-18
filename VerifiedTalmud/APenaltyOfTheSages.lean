import VerifiedTalmud.Catalog
/-! 53a:11. The flag says whether the Sages penalized her. No: a penalty of the Sages. -/
namespace Talmud.APenaltyOfTheSages
open Catalog

def words : List String := ["התם", "קנסא", "הוא", "דקנסוה", "רבנן"]

abbrev forfeits2526 (penalized : Bool) : Bool := penalized

theorem textualCase  :
    ((words.drop 0).take 3 = ["התם", "קנסא", "הוא"]) ∧
    (forfeits2526 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["דקנסוה", "רבנן"]) ∧
    (forfeits2526 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.APenaltyOfTheSages
