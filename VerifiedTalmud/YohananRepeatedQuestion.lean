import VerifiedTalmud.Catalog
/-! 84a:7. The conjunction is attached to the title in the question. Count the personal name itself. The Sabbath reference comes between the two mentions. The attribution of the reply follows the second. -/
namespace Talmud.YohananRepeatedQuestion
open Catalog

def words : List String := ["ממאי", "הוה", "מחמימי", "חמימי", "דחיטי", "ומשיורי", "כסא", "דהרסנא", "ומאי", "סימניה", "כד", "רמי", "מידי", "בככיה", "ואתא", "דמא", "מבי", "דרי", "רבי", "יוחנן", "כי", "חש", "בצפידנא", "עבד", "הכי", "בשבתא", "ואיתסי", "ורבי", "יוחנן", "היכי", "עביד", "הכי", "אמר", "ר\"נ", "בר", "יצחק", "שאני", "צפידנא", "הואיל", "ומתחיל", "בפה", "וגומר", "בבני", "מעיים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 19).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 33).take 1 = ["ר\"נ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 18).take 5 = ["רבי", "יוחנן", "כי", "חש", "בצפידנא"] ∧
     (words.drop 27).take 5 = ["ורבי", "יוחנן", "היכי", "עביד", "הכי"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 25).take 2 = ["בשבתא", "ואיתסי"] ∧
     (words.drop 32).take 4 = ["אמר", "ר\"נ", "בר", "יצחק"]) ∧
    (hits.headD 0 < 25 ∧ 25 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 32) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananRepeatedQuestion
