import VerifiedTalmud.Catalog
/-! 27b:12. Record the person named before and after the correction. Count the place and the prayer together with the person. -/
namespace Talmud.UllaCorrectsReport
open Catalog

def words : List String := ["כי", "אתא", "עולא", "אמר", "בצד", "תמרה", "הוה", "ולא", "בצד", "עמוד", "הוה", "ולא", "ר'", "ישמעאל", "ברבי", "יוסי", "הוה", "אלא", "ר'", "אלעזר", "בר'", "יוסי", "הוה", "ולא", "של", "שבת", "בערב", "שבת", "הוה", "אלא", "של", "מוצאי", "שבת", "בשבת", "הוה:"]

abbrev subject (corrected : Bool) : Person := if corrected then «rabbi-elazar-b-yose» else «rabbi-yishmael-b-yose»

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 13).take 3 = ["ישמעאל", "ברבי", "יוסי"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 19).take 3 = ["אלעזר", "בר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 11).take 12 = ["ולא", "ר'", "ישמעאל", "ברבי", "יוסי", "הוה", "אלא", "ר'", "אלעזר", "בר'", "יוסי", "הוה"]) ∧
    (subject true = «rabbi-elazar-b-yose» ∧ subject false = «rabbi-yishmael-b-yose») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 4).take 7 = ["בצד", "תמרה", "הוה", "ולא", "בצד", "עמוד", "הוה"] ∧
     (words.drop 30).take 5 = ["של", "מוצאי", "שבת", "בשבת", "הוה:"]) ∧
    (k = 2 → k + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UllaCorrectsReport
