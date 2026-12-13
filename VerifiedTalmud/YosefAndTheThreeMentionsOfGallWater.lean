import VerifiedTalmud.Catalog
/-! 19b:21. Counting both words together finds one mention in the proposal and two more in the negative answer. The phrases on either side of the expression for writing over something are identical. The rejection addresses superimposing the same medium. -/
namespace Talmud.YosefAndTheThreeMentionsOfGallWater
open Catalog

def words : List String := ["ההוא", "גברא", "דעל", "לבי", "כנישתא", "שקל", "ספר", "תורה", "יהיב", "לה", "לדביתהו", "ואמר", "לה", "הא", "גיטך", "אמר", "רב", "יוסף", "למאי", "ליחוש", "לה", "אי", "משום", "מי", "מילין", "אין", "מי", "מילין", "על", "גבי", "מי", "מילין"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 23).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 16).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 3 = ["שקל", "ספר", "תורה"] ∧
     (words.drop 18).take 3 = ["למאי", "ליחוש", "לה"] ∧
     (words.drop 21).take 4 = ["אי", "משום", "מי", "מילין"]) ∧
    (hits = [21 + 2, 25 + 1, words.length - 2]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 25).take 7 = ["אין", "מי", "מילין", "על", "גבי", "מי", "מילין"]) ∧
    (let a := (words.drop 25).take 7; (a.drop 1).take 2 = a.drop 5 ∧ (a.drop 5).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefAndTheThreeMentionsOfGallWater
