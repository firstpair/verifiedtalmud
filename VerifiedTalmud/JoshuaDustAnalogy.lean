import VerifiedTalmud.Catalog
/-! 91a:18. Locate the two uses around the attribution to Rabbi Yehoshua ben Levi. Compare the word for dust in the explanation with the one in the citation from Nahum. -/
namespace Talmud.JoshuaDustAnalogy
open Catalog

def words : List String := ["ורבנן", "האי", "בהאבקו", "עמו", "מאי", "דרשי", "ביה", "מבעי", "ליה", "לכאידך", "דר'", "יהושע", "בן", "לוי", "דאמר", "ר'", "יהושע", "ב\"ל", "מלמד", "שהעלו", "אבק", "מרגלותם", "עד", "כסא", "הכבוד", "כתיב", "הכא", "בהאבקו", "עמו", "וכתיב", "התם", "(נחום", "א,", "ג)", "וענן", "אבק", "רגליו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 2).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 11).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 1).take 3 = ["האי", "בהאבקו", "עמו"] ∧
     (words.drop 25).take 4 = ["כתיב", "הכא", "בהאבקו", "עמו"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 11 ∧ 11 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 19).take 3 = ["שהעלו", "אבק", "מרגלותם"] ∧
     (words.drop 34).take 3 = ["וענן", "אבק", "רגליו"]) ∧
    (20 < hits.reverse.headD 0 ∧ hits.reverse.headD 0 < 35) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JoshuaDustAnalogy
