import VerifiedTalmud.Catalog
/-! 17a:9. Strip the single-letter destination prefix and the two-letter onward prefix. Compare the repeated names of the netherworld and Tarmod as places. Verify the repeated Meishon stem and retain the punctuation of the final Harpanya token. -/
namespace Talmud.LinkedDestinationsInTheRollingMeasureProverb
open Catalog

def words : List String := ["והיינו", "דאמרי", "אינשי", "קבא", "רבא", "וקבא", "זוטא", "מיגנדר", "ואזיל", "לשאול", "ומשאול", "לתרמוד", "ומתרמוד", "למישן", "וממישן", "להרפניא:"]

abbrev itinerary := words.drop 9
abbrev bare (i prefixSize : Nat) := ((itinerary[i]?.getD "").toList).drop prefixSize

theorem textualCase  :
    ((words.drop 7).take 5 = ["מיגנדר", "ואזיל", "לשאול", "ומשאול", "לתרמוד"] ∧
     (words.drop 12).take 2 = ["ומתרמוד", "למישן"]) ∧
    (bare 0 1 = bare 1 2 ∧ bare 2 1 = bare 3 2 ∧ bare 0 1 ≠ bare 2 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 2 = ["וממישן", "להרפניא:"]) ∧
    (bare 4 1 = bare 5 2 ∧ itinerary.getLast? = some "להרפניא:") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LinkedDestinationsInTheRollingMeasureProverb
