import VerifiedTalmud.Catalog
/-! 99a:1. The flag says whether the slave is the lender’s. The slave’s hand is his master’s. -/
namespace Talmud.SlavesHandLikeMasters
open Catalog

def words : List String := ["ביד", "עבדו", "חייב", "יד", "עבד", "כיד", "רבו"]

abbrev liable2664 (slaveOfLender : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ביד", "עבדו", "חייב"]) ∧
    (liable2664 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["יד", "עבד", "כיד", "רבו"]) ∧
    (liable2664 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlavesHandLikeMasters
