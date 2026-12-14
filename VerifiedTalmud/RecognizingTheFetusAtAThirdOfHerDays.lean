import VerifiedTalmud.Catalog
/-! 37a:9. Months of pregnancy are counted from conception. A third of her days is three months for a nine-month pregnancy. The first flag says the pregnancy was recognized at three months, the second that the rule holds only for most women. If every nine-month pregnancy were recognized then, the child would certainly be a seven-month birth; since the rule holds only for most, the majority is merely weakened. -/
namespace Talmud.RecognizingTheFetusAtAThirdOfHerDays
open Catalog

def words : List String := ["אי", "כל", "היולדת", "לתשעה", "עוברה", "ניכר", "לשליש", "ימיה", "הא", "מדלא", "הוכר", "לשליש", "ימיה", "עוברה", "ודאי", "בר", "שבעה", "לבתראה", "הוא", "אלא", "אימא", "רוב", "היולדת", "לתשעה", "עוברה", "ניכר", "לשליש", "ימיה", "והאי", "מדלא", "הוכר", "לשליש", "ימיה", "איתרע", "ליה", "רובא"]

abbrev recognizedAt (pregnancyMonths : Nat) : Nat := pregnancyMonths / 3
abbrev certainlySevenMonth (recognizedAtThird majorityOnly : Bool) : Bool := !recognizedAtThird && !majorityOnly

theorem textualCase  :
    ((words.drop 4).take 4 = ["עוברה", "ניכר", "לשליש", "ימיה"]) ∧
    (recognizedAt 9 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 3 = ["איתרע", "ליה", "רובא"]) ∧
    (certainlySevenMonth false false = true ∧ certainlySevenMonth false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecognizingTheFetusAtAThirdOfHerDays
