import VerifiedTalmud.Catalog
/-! 53b:3. The flag says whether vowed from cabbage. Permitted. -/
namespace Talmud.CabbageAndAsparagus
open Catalog

def words : List String := ["מתני׳", "מן", "הכרוב", "אסור", "באיספרגוס", "מן", "האיספרגוס", "מותר", "בכרוב"]

abbrev forbidden5078 (fromCabbage : Bool) : Bool := fromCabbage

theorem textualCase  :
    ((words.drop 1).take 4 = ["מן", "הכרוב", "אסור", "באיספרגוס"]) ∧
    (forbidden5078 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["מן", "האיספרגוס", "מותר", "בכרוב"]) ∧
    (forbidden5078 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CabbageAndAsparagus
