import VerifiedTalmud.Catalog
/-! 4a:20. The flag says whether it was the next day. Rav Pappa spoke to him. -/
namespace Talmud.WhenHeCameTheNextDay
open Catalog

def words : List String := ["כי", "אתא", "למחר", "אמר", "ליה"]

abbrev returned2737 (nextDay : Bool) : Bool := nextDay

theorem textualCase  :
    ((words.drop 0).take 3 = ["כי", "אתא", "למחר"]) ∧
    (returned2737 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["אמר", "ליה"]) ∧
    (returned2737 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenHeCameTheNextDay
