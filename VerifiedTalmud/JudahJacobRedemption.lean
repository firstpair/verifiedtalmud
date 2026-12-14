import VerifiedTalmud.Catalog
/-! 19b:18. Count the three occurrences of ‘now’ after Rav Yehuda’s answer. The last negation has an attached conjunction. Locate the references to father and grandfather on opposite sides of the final occurrence. -/
namespace Talmud.JudahJacobRedemption
open Catalog

def words : List String := ["(ישעיהו", "כט,", "כב)", "לכן", "כה", "אמר", "ה'", "אל", "בית", "יעקב", "אשר", "פדה", "את", "אברהם", "וכי", "היכן", "מצינו", "ביעקב", "שפדאו", "לאברהם", "אמר", "רב", "יהודה", "שפדאו", "מצער", "גידול", "בנים", "והיינו", "דכתיב", "(ישעיהו", "כט,", "כב)", "לא", "עתה", "יבוש", "יעקב", "וגו'", "לא", "עתה", "יבוש", "יעקב", "מאביו", "ולא", "עתה", "פניו", "יחוורו", "מאבי", "אביו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 33).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 9).take 1 = ["יעקב"]) else
  if p = «abraham» then decide ((words.drop 13).take 1 = ["אברהם"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 4 = ["אשר", "פדה", "את", "אברהם"] ∧
     (words.drop 20).take 7 = ["אמר", "רב", "יהודה", "שפדאו", "מצער", "גידול", "בנים"]) ∧
    (hits.length = 3 ∧ 22 < hits.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jacob» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 41).take 7 = ["מאביו", "ולא", "עתה", "פניו", "יחוורו", "מאבי", "אביו"]) ∧
    (41 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 46) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudahJacobRedemption
