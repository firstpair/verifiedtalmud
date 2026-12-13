import VerifiedTalmud.Catalog
/-! 52a:19. The two-hair expression occurs once in each report, with Rava’s name separating the occurrences. The first two words agree. The third word already differs, so counting alone cannot distinguish the descriptions. -/
namespace Talmud.UkvaAndRavaDistinguishLengthFromCount
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "לא", "שירבה", "השחור", "ממש", "אלא", "כדי", "שיהיו", "שתי", "שערות", "שוכבות", "ונראות", "כמי", "שירבה", "השחור", "על", "הלבן", "רבא", "אמר", "שתי", "שערות", "המקיפות", "משפה", "לשפה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 13).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 4).take 2 = ["מר", "עוקבא"]) else
  if p = «rava» then decide ((words.drop 22).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["שתי", "שערות", "שוכבות"] ∧
     (words.drop 22).take 5 = ["רבא", "אמר", "שתי", "שערות", "המקיפות"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 2 < 22 ∧ 22 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 2 = ["שוכבות", "ונראות"] ∧
     (words.drop 26).take 3 = ["המקיפות", "משפה", "לשפה"]) ∧
    (let x := (words.drop 13).take 3; let y := (words.drop 24).take 3; x.take 2 = y.take 2 ∧ x[2]? ≠ y[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UkvaAndRavaDistinguishLengthFromCount
