import VerifiedTalmud.Catalog
/-! 15a:20. The flag says whether the field was bought from a robber. A buyer from a robber. -/
namespace Talmud.BuyerFromARobber
open Catalog

def words : List String := ["והונא", "חברין", "מוקים", "לה", "במילי", "אחריני", "בלוקח", "מגזלן"]

abbrev victimGetsEnhancement3324 (fromRobber : Bool) : Bool := fromRobber

theorem textualCase  :
    ((words.drop 0).take 6 = ["והונא", "חברין", "מוקים", "לה", "במילי", "אחריני"]) ∧
    (victimGetsEnhancement3324 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["בלוקח", "מגזלן"]) ∧
    (victimGetsEnhancement3324 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuyerFromARobber
