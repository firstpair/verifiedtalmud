import VerifiedTalmud.Catalog
/-! 52a:15. The first flag records capture during the husband’s lifetime and the second whether he is alive when ransom is sought. This is the teaching Rav told Levi to follow. The obligation in this teaching rests on the husband alone. -/
namespace Talmud.HeirsAndCaptiveWidow
open Catalog

def words : List String := ["לוי", "סבר", "למיעבד", "עובדא", "כי", "הא", "מתניתא", "א\"ל", "רב", "הכי", "אמר", "חביבי", "לית", "הלכתא", "כי", "הא", "מתניתא", "אלא", "כי", "הא", "דתניא", "נשבית", "לאחר", "מיתת", "בעלה", "אין", "היתומין", "חייבין", "לפדותה", "ולא", "עוד", "אלא", "אפילו", "נשבית", "בחיי", "בעלה", "ואחר", "כך", "מת", "בעלה", "אין", "היתומין", "חייבין", "לפדותה", "שאין", "אני", "קורא", "בה", "ואותבינך", "לאינתו"]

abbrev owed (_capturedInLifetime husbandAlive : Bool) := husbandAlive

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 1 = ["לוי"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["רב", "הכי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 8 = ["נשבית", "לאחר", "מיתת", "בעלה", "אין", "היתומין", "חייבין", "לפדותה"]) ∧
    (owed false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c a : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 12 = ["אפילו", "נשבית", "בחיי", "בעלה", "ואחר", "כך", "מת", "בעלה", "אין", "היתומין", "חייבין", "לפדותה"]) ∧
    (owed c a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.HeirsAndCaptiveWidow
