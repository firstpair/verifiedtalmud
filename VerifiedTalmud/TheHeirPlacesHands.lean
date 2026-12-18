import VerifiedTalmud.Catalog
/-! 93a:2. The flag says whether he is the heir. Yes. -/
namespace Talmud.TheHeirPlacesHands
open Catalog

def words : List String := ["היורש", "סומך:"]

abbrev places3010 (heir : Bool) : Bool := heir

theorem textualCase  :
    ((words.drop 0).take 1 = ["היורש"]) ∧
    (places3010 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["סומך:"]) ∧
    (places3010 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHeirPlacesHands
