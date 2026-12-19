import VerifiedTalmud.Catalog
/-! 75b:1. Each uniform. Forbidden. -/
namespace Talmud.PlowingDrySeasonRainySeason
open Catalog

def words : List String := ["כל", "ימי", "גריד", "אחד", "כל", "ימי", "רביעה", "אחת", "לא", "יאמר", "לו", "חרוש", "עמי", "בגריד", "ואני", "אחרוש", "עמך", "ברביעה"]

abbrev allowed3822 (sameSeason : Bool) : Bool := sameSeason

theorem textualCase  :
    ((words.drop 0).take 8 = ["כל", "ימי", "גריד", "אחד", "כל", "ימי", "רביעה", "אחת"]) ∧
    (allowed3822 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 10 = ["לא", "יאמר", "לו", "חרוש", "עמי", "בגריד", "ואני", "אחרוש", "עמך", "ברביעה"]) ∧
    (allowed3822 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlowingDrySeasonRainySeason
