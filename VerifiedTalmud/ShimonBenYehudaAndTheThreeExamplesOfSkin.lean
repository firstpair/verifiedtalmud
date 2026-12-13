import VerifiedTalmud.Catalog
/-! 55b:22. The exact singular noun occurs three times. Each occurrence follows an introductory numeral and precedes the appeal to the more general list. The second report places the patronymic before the attribution. Its last two words repeat the teacher’s short name and the examples begin immediately afterward. -/
namespace Talmud.ShimonBenYehudaAndTheThreeExamplesOfSkin
open Catalog

def words : List String := ["אליעזר", "בן", "יהודה", "איש", "איבלים", "אמר", "משום", "רבי", "יעקב", "וכן", "היה", "רבי", "שמעון", "בן", "יהודה", "(איש)", "עיכוס", "אומר", "משום", "רבי", "שמעון", "אחד", "עור", "בית", "הפרסות", "ואחד", "עור", "הראש", "של", "עגל", "הרך", "ואחד", "עור", "של", "תחת", "האליה", "וכל", "שמנו", "חכמים", "גבי", "טומאה", "אלו", "שעורותיהן", "כבשרן"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 22).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 3 = ["משום", "רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 4 = ["אחד", "עור", "בית", "הפרסות"] ∧
     (words.drop 25).take 3 = ["ואחד", "עור", "הראש"] ∧
     (words.drop 31).take 5 = ["ואחד", "עור", "של", "תחת", "האליה"]) ∧
    (hits = [21 + 1, 25 + 1, 31 + 1] ∧ hits.getLast?.getD 0 < 36) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["וכן", "היה", "רבי", "שמעון", "בן", "יהודה"] ∧
     (words.drop 17).take 4 = ["אומר", "משום", "רבי", "שמעון"] ∧
     (words.drop 36).take 3 = ["וכל", "שמנו", "חכמים"]) ∧
    (let x := (words.drop 11).take 4; let y := (words.drop 17).take 4; x.take 2 = y.drop 2 ∧ 17 + 4 = 21) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonBenYehudaAndTheThreeExamplesOfSkin
