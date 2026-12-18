import VerifiedTalmud.Catalog
/-! 36b:1. The flag says whether the whole nation accepts it (Malachi 3:9). Without the whole nation, no. -/
namespace Talmud.DecreeNeedsTheWholeNation
open Catalog

def words : List String := ["(מלאכי", "ג,", "ט)", "במארה", "אתם", "נארים", "ואותי", "אתם", "קובעים", "הגוי", "כולו", "אי", "איכא", "גוי", "כולו", "אין", "אי", "לא", "לא"]

abbrev instituted2450 (wholeNation : Bool) : Bool := wholeNation

theorem textualCase  :
    ((words.drop 9).take 2 = ["הגוי", "כולו"]) ∧
    (instituted2450 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["אי", "איכא", "גוי", "כולו", "אין", "אי", "לא", "לא"]) ∧
    (instituted2450 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DecreeNeedsTheWholeNation
