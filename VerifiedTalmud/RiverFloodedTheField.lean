import VerifiedTalmud.Catalog
/-! 117b:14. The flag says whether it flooded. Yours is before you. -/
namespace Talmud.RiverFloodedTheField
open Catalog

def words : List String := ["מתני׳", "שטפה", "נהר", "אומר", "לו", "הרי", "שלך", "לפניך:"]

abbrev pays2608 (flooded : Bool) : Bool := !flooded

theorem textualCase  :
    ((words.drop 1).take 2 = ["שטפה", "נהר"]) ∧
    (pays2608 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["אומר", "לו", "הרי", "שלך", "לפניך:"]) ∧
    (pays2608 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RiverFloodedTheField
