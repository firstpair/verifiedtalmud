import VerifiedTalmud.Catalog
/-! 118b:7. Count complete repetitions of the four-word attribution and refrain within this paragraph. Compute the refrain starts. The pair of Sabbath actions falls between the third and fourth openings. -/
namespace Talmud.YoseFourAspirations
open Catalog

def words : List String := ["וא\"ר", "יוסי", "יהא", "חלקי", "ממתי", "בחולי", "מעיים", "דאמר", "מר", "רובן", "של", "צדיקים", "מתים", "בחולי", "מעיים", "וא\"ר", "יוסי", "יהא", "חלקי", "ממתי", "בדרך", "מצוה", "וא\"ר", "יוסי", "יהא", "חלקי", "ממכניסי", "שבת", "בטבריא", "וממוציאי", "שבת", "בצפורי", "וא\"ר", "יוסי", "יהא", "חלקי", "ממושיבי", "בהמ\"ד", "ולא", "ממעמידי", "בהמ\"ד"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 0).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 7 = ["וא\"ר", "יוסי", "יהא", "חלקי", "ממתי", "בחולי", "מעיים"] ∧
     (words.drop 34).take 4 = ["יהא", "חלקי", "ממושיבי", "בהמ\"ד"]) ∧
    (hits.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 3 = ["ממתי", "בדרך", "מצוה"] ∧
     (words.drop 26).take 6 = ["ממכניסי", "שבת", "בטבריא", "וממוציאי", "שבת", "בצפורי"]) ∧
    (hits = [0, 15, 22, 32] ∧ 22 < 26 ∧ 26 < 29 ∧ 29 < 32) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseFourAspirations
