import VerifiedTalmud.Catalog
/-! 50a:13. The same two-word introduction follows the names twice, once before studying and again before writing. The formula leaves the speakers unassigned. The descriptions have the same second word but the second spans twice as many words, including the additional books and lending to others. -/
namespace Talmud.HunaAndHisdaOnEnduringCharity
open Catalog

def words : List String := ["(תהלים", "קיב,", "ג)", "הון", "ועושר", "בביתו", "וצדקתו", "עומדת", "לעד", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "זה", "הלומד", "תורה", "ומלמדה", "וחד", "אמר", "זה", "הכותב", "תורה", "נביאים", "וכתובים", "ומשאילן", "לאחרים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 14).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 12).take 1 = ["חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 4 = ["רב", "הונא", "ורב", "חסדא"] ∧
     (words.drop 13).take 6 = ["חד", "אמר", "זה", "הלומד", "תורה", "ומלמדה"] ∧
     (words.drop 19).take 5 = ["וחד", "אמר", "זה", "הכותב", "תורה"]) ∧
    (hits = [16 - 2, 22 - 2] ∧ 12 < hits.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 16).take 3 = ["הלומד", "תורה", "ומלמדה"] ∧
     (words.drop 22).take 6 = ["הכותב", "תורה", "נביאים", "וכתובים", "ומשאילן", "לאחרים"]) ∧
    (let a := (words.drop 16).take 3; let b := (words.drop 22).take 6; a[1]? = b[1]? ∧ a.length = 3 ∧ b.length = 2 * a.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaAndHisdaOnEnduringCharity
