import VerifiedTalmud.Catalog
/-! 56a:4. The address to Abaye precedes the address to Rava. Both lie within the two complete occurrences. The second quotation follows the chain ending in Rav. The gloss begins immediately after its fifth word. -/
namespace Talmud.AbayeRavaDreamVerse
open Catalog

def words : List String := ["אקריין", "(דברים", "כח,", "לב)", "בניך", "ובנותיך", "נתונים", "לעם", "אחר", "לאביי", "א\"ל", "בנך", "ובנתך", "נפישין", "את", "אמרת", "לקריבך", "והיא", "אמרה", "לקריבה", "ואכפה", "לך", "ויהבת", "להון", "לקריבה", "דהוי", "כעם", "אחר", "לרבא", "א\"ל", "דביתהו", "שכיבא", "ואתו", "בניה", "ובנתיה", "לידי", "איתתא", "אחריתי", "דאמר", "רבא", "אמר", "ר'", "ירמיה", "בר", "אבא", "אמר", "רב", "מאי", "דכתיב", "בניך", "ובנותיך", "נתונים", "לעם", "אחר", "זו", "אשת", "האב"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 5).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 39).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 9).take 1 = ["לאביי"]) else
  if p = «rav» then decide ((words.drop 46).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 1 = ["לאביי"] ∧
     (words.drop 28).take 1 = ["לרבא"] ∧
     (words.drop 4).take 5 = ["בניך", "ובנותיך", "נתונים", "לעם", "אחר"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 5 = 9 ∧ 9 < 28 ∧ 28 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 4 = ["אמר", "רב", "מאי", "דכתיב"] ∧
     (words.drop 54).take 3 = ["זו", "אשת", "האב"]) ∧
    (45 + 4 = hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 + 5 = 54) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeRavaDreamVerse
