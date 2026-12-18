import VerifiedTalmud.Catalog
/-! 107a:1. The flag says whether the last measure was given. It suits both. -/
namespace Talmud.SuitableForSellerAndBuyer
open Catalog

def words : List String := ["התם", "עבוד", "רבנן", "מילתא", "דניחא", "ליה", "למוכר", "וניחא", "ליה", "ללוקח"]

abbrev complete3064 (lastMeasured : Bool) : Bool := lastMeasured

theorem textualCase  :
    ((words.drop 0).take 4 = ["התם", "עבוד", "רבנן", "מילתא"]) ∧
    (complete3064 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["דניחא", "ליה", "למוכר", "וניחא", "ליה", "ללוקח"]) ∧
    (complete3064 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuitableForSellerAndBuyer
