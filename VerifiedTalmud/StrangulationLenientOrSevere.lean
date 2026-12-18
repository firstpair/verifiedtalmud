import VerifiedTalmud.Catalog
/-! 52b:18. The flag says whether strangulation is the more lenient death. There the answer fails. -/
namespace Talmud.StrangulationLenientOrSevere
open Catalog

def words : List String := ["הניחא", "למאן", "דאמר", "חנק", "קל", "אלא", "למ\"ד", "חנק", "חמור", "מאי", "איכא", "למימר"]

abbrev works2364 (strangulationLenient : Bool) : Bool := strangulationLenient

theorem textualCase  :
    ((words.drop 0).take 5 = ["הניחא", "למאן", "דאמר", "חנק", "קל"]) ∧
    (works2364 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["אלא", "למ\"ד", "חנק", "חמור", "מאי", "איכא", "למימר"]) ∧
    (works2364 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrangulationLenientOrSevere
