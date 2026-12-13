import VerifiedTalmud.Catalog
/-! 27b:4. The expression for linen garments occurs twice, straddling the clause about the people following his example. The last linen reference ends before Pappa’s report begins. Its description of contemporary practice instead includes the one-zuz detail. -/
namespace Talmud.GamlielAndTheSpreadOfLinenShrouds
open Catalog

def words : List String := ["בראשונה", "היתה", "הוצאת", "המת", "קשה", "לקרוביו", "יותר", "ממיתתו", "עד", "שהיו", "קרוביו", "מניחין", "אותו", "ובורחין", "עד", "שבא", "רבן", "גמליאל", "ונהג", "קלות", "ראש", "בעצמו", "ויצא", "בכלי", "פשתן", "ונהגו", "העם", "אחריו", "לצאת", "בכלי", "פשתן", "אמר", "רב", "פפא", "והאידנא", "נהוג", "עלמא", "אפילו", "בצרדא", "בר", "זוזא:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 23).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 32).take 2 = ["רב", "פפא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 16).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 22).take 3 = ["ויצא", "בכלי", "פשתן"] ∧
     (words.drop 25).take 3 = ["ונהגו", "העם", "אחריו"] ∧
     (words.drop 28).take 3 = ["לצאת", "בכלי", "פשתן"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 2 ≤ 25 ∧ 27 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 31).take 3 = ["אמר", "רב", "פפא"] ∧
     (words.drop 34).take 3 = ["והאידנא", "נהוג", "עלמא"] ∧
     (words.drop 37).take 4 = ["אפילו", "בצרדא", "בר", "זוזא:"]) ∧
    (hits.getLast?.getD 0 + 2 ≤ 31 ∧ 31 < 38) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GamlielAndTheSpreadOfLinenShrouds
