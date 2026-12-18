import VerifiedTalmud.Catalog
/-! 89a:10. The flag says whether the asset is tangible. Mere words are not mortgaged. -/
namespace Talmud.MereWordsNotMortgaged
open Catalog

def words : List String := ["אלא", "טובת", "הנאה", "מילי", "נינהו", "ומילי", "לא", "משתעבדי"]

abbrev mortgaged2987 (tangible : Bool) : Bool := tangible

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלא", "טובת", "הנאה", "מילי", "נינהו"]) ∧
    (mortgaged2987 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["ומילי", "לא", "משתעבדי"]) ∧
    (mortgaged2987 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MereWordsNotMortgaged
