import VerifiedTalmud.Catalog
/-! 111b:19. In Rabbi Yoḥanan’s exposition, removing the vav from the second expression recovers the first form. The first two letters and the last letter remain in place around the inserted vav. -/
namespace Talmud.YohananSmileReading
open Catalog

def words : List String := ["מסייע", "ליה", "לר'", "יוחנן", "דאמר", "ר'", "יוחנן", "טוב", "המלבין", "שינים", "לחבירו", "יותר", "ממשקהו", "חלב", "שנאמר", "ולבן", "שנים", "מחלב", "אל", "תקרי", "לבן", "שינים", "אלא", "לבון", "שינים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def firstForm := letters (words.getD 20 "")
def secondForm := letters (words.getD 23 "")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 7 = ["אל", "תקרי", "לבן", "שינים", "אלא", "לבון", "שינים"]) ∧
    (secondForm.erase 'ו' = firstForm ∧ secondForm.length = firstForm.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["טוב", "המלבין", "שינים", "לחבירו", "יותר", "ממשקהו", "חלב"]) ∧
    (secondForm = firstForm.take 2 ++ ['ו'] ++ firstForm.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananSmileReading
