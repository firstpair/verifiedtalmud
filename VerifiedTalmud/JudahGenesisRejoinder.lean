import VerifiedTalmud.Catalog
/-! 57b:10. Normalize the reference punctuation and count the two Genesis 2:24 references in the supplied edition. The first reference introduces the objection. The second follows the attribution to Rav Yehuda and precedes the quoted plural verb. -/
namespace Talmud.JudahGenesisRejoinder
open Catalog

def words : List String := ["אימא", "בת", "נח", "שזינתה", "לא", "תיהרג", "דכתיב", "(בראשית", "ב,", "כד)", "על", "כן", "יעזב", "איש", "ולא", "אשה", "א\"ל", "הכי", "אמר", "רב", "יהודה", "(בראשית", "ב,", "כד)", "והיו", "לבשר", "אחד", "הדר", "ערבינהו", "קרא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 7).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 20).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 6 = ["על", "כן", "יעזב", "איש", "ולא", "אשה"] ∧
     (words.drop 24).take 6 = ["והיו", "לבשר", "אחד", "הדר", "ערבינהו", "קרא"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 4 = ["הכי", "אמר", "רב", "יהודה"]) ∧
    (hits.headD 0 < 20 ∧ 20 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudahGenesisRejoinder
