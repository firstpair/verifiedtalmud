import VerifiedTalmud.Catalog
/-! 10b:12. The four cues begin with time and the president of the court. Need and kid complete the cues. The restriction that follows is incomplete on this page and its condition is left to 11a. -/
namespace Talmud.TheMnemonicForIntercalation
open Catalog

def words : List String := ["זמן", "נשיא", "צריך", "גדי", "סימן:", "ת\"ר", "אין", "מעברין", "את", "השנה", "אלא"]

abbrev cues454 := ["זמן","נשיא","צריך","גדי"]

theorem textualCase  :
    ((words.drop 0).take 5 = ["זמן", "נשיא", "צריך", "גדי", "סימן:"]) ∧
    (cues454.take 2 = ["זמן","נשיא"] ∧ cues454.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["צריך", "גדי", "סימן:"] ∧
     (words.drop 6).take 5 = ["אין", "מעברין", "את", "השנה", "אלא"]) ∧
    (cues454.drop 2 = ["צריך","גדי"] ∧ "אלא" ∉ cues454) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMnemonicForIntercalation
