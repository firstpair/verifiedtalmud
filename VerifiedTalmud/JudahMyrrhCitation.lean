import VerifiedTalmud.Catalog
/-! 9b:18. Count the two-word formula in Rav Yehuda’s report and in the quotation from Esther. The words for six months immediately precede the second occurrence and come after the citation marker. -/
namespace Talmud.JudahMyrrhCitation
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "בנות", "ישראל", "שהגיעו", "לפירקן", "ולא", "הגיעו", "לשנים", "עניות", "טופלות", "אותן", "בסיד", "עשירות", "טופלות", "אותן", "בסולת", "בנות", "מלכים", "בשמן", "המור", "שנאמר", "(אסתר", "ב,", "יב)", "ששה", "חדשים", "בשמן", "המור"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 20).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 4 = ["בנות", "מלכים", "בשמן", "המור"] ∧
     (words.drop 26).take 4 = ["ששה", "חדשים", "בשמן", "המור"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 22).take 6 = ["שנאמר", "(אסתר", "ב,", "יב)", "ששה", "חדשים"]) ∧
    (hits.headD 0 < 22 ∧ 22 < 26 ∧ hits.reverse.headD 0 = 26 + 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudahMyrrhCitation
