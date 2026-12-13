import VerifiedTalmud.Catalog
/-! 16a:3. Compare the three speech introductions as printed. The first two begin with the same two words. The last contracts that introduction into a single abbreviated token. The ambiguous identities of the first two speakers remain unassigned. The question markers precede the second reported answer. The marker for present practice comes after that answer and before the final attribution. -/
namespace Talmud.AshiAndTheThreeSpeechIntroductions
open Catalog

def words : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "אין", "מוכרין", "להן", "עששיות", "של", "ברזל", "מ\"ט", "משום", "דחלשי", "מינייהו", "כלי", "זיין", "אי", "הכי", "אפילו", "מרי", "וחציני", "נמי", "אמר", "רב", "זביד", "בפרזלא", "הינדואה", "והאידנא", "דקא", "מזבנינן", "א\"ר", "אשי", "לפרסאי", "דמגנו", "עילוון:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def introductions := [(words.drop 0).take 3,(words.drop 23).take 3,(words.drop 31).take 2].map (fun c => c.map letters)
def positions : List Nat := [0, 11, 17, 23, 28, 31]

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 32).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "אדא", "בר", "אהבה"] ∧
     (words.drop 23).take 3 = ["אמר", "רב", "זביד"] ∧
     (words.drop 31).take 2 = ["א\"ר", "אשי"]) ∧
    (introductions.map List.length = [3,3,2] ∧ (introductions.take 2).map (fun c => c.take 2) = List.replicate 2 ["אמר".toList,"רב".toList] ∧ introductions.getLast?.getD [] = ["אר".toList,"אשי".toList]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 1 = ["מ\"ט"] ∧
     (words.drop 17).take 2 = ["אי", "הכי"] ∧
     (words.drop 28).take 1 = ["והאידנא"] ∧
     (words.drop 31).take 2 = ["א\"ר", "אשי"]) ∧
    (positions.Pairwise (· < ·) ∧ positions.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiAndTheThreeSpeechIntroductions
