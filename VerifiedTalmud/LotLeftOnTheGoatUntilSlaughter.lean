import VerifiedTalmud.Catalog
/-! 40b:7–9. The first flag says the verse reads “came up”, the second the reading that the lot stays until slaughter. Had it said only “upon which”, one would leave the lot on the goat. It means leaving the lot on until slaughter; once it came up, that is no longer needed. The baraita says nothing on whether the drawing itself is indispensable. -/
namespace Talmud.LotLeftOnTheGoatUntilSlaughter
open Catalog

def paragraph7 : List String := ["ת\"ש", "אילו", "נאמר", "את", "השעיר", "אשר", "עליו", "הייתי", "אומר", "יניחנו", "עליו", "ת\"ל", "עלה", "כיון", "שעלה", "שוב", "אינו", "צריך"]
def paragraph8 : List String := ["למאי", "אילימא", "למצוה", "מכלל", "דהנחה", "מצוה", "נמי", "לא", "אלא", "לאו", "לעכב", "ושמע", "מינה", "הגרלה", "מעכבא", "הנחה", "לא", "מעכבא"]
def paragraph9 : List String := ["אמר", "רבא", "הכי", "קאמר", "אילו", "נאמר", "אשר", "עליו", "הייתי", "אומר", "יניחנו", "עליו", "עד", "שעת", "שחיטה", "ת\"ל", "אשר", "עלה", "כיון", "שעלה", "שוב", "אינו", "צריך"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev keepLotOn (verseSaysCameUp untilSlaughterReading : Bool) : Bool := !verseSaysCameUp && untilSlaughterReading

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 36).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 6 = ["אילו", "נאמר", "את", "השעיר", "אשר", "עליו"]) ∧
    (keepLotOn false true = true ∧ keepLotOn true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 5 = ["יניחנו", "עליו", "עד", "שעת", "שחיטה"]) ∧
    (keepLotOn v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LotLeftOnTheGoatUntilSlaughter
