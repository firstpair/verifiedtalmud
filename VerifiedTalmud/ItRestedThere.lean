import VerifiedTalmud.Catalog
/-! 9a:1. The flag says whether the object came to rest above. There it did not rest; here it did. -/
namespace Talmud.ItRestedThere
open Catalog

def words : List String := ["דרך", "עליו", "חייב", "התם", "לא", "נח", "הכא", "נח:"]

abbrev liable2777 (rested : Bool) : Bool := !rested

theorem textualCase  :
    ((words.drop 0).take 3 = ["דרך", "עליו", "חייב"]) ∧
    (liable2777 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["התם", "לא", "נח", "הכא", "נח:"]) ∧
    (liable2777 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItRestedThere
