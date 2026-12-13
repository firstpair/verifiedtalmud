import VerifiedTalmud.Catalog
/-! 23a:1–2. The citation begins with the same pair of words used to conclude the inference. Both doubled adjectives precede the final appeal to the opening words. -/
namespace Talmud.PappaTwoUnions
open Catalog

def paragraph1 : List String := ["ואימא", "פרט", "לחייבי", "לאוין", "אמר", "רב", "פפא", "חייבי", "לאוין", "תפשי", "בהו", "קדושין"]
def paragraph2 : List String := ["דכתיב", "(דברים", "כא,", "טו)", "כי", "תהיין", "לאיש", "שתי", "נשים", "האחת", "אהובה", "והאחת", "שנואה", "וכי", "יש", "אהובה", "לפני", "המקום", "ויש", "שנואה", "לפני", "המקום", "אלא", "אהובה", "אהובה", "בנישואיה", "שנואה", "שנואה", "בנישואיה", "ואמר", "רחמנא", "כי", "תהיין"]

def words : List String := paragraph1 ++ paragraph2
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 16).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 3 = ["אמר", "רב", "פפא"] ∧
     (words.drop 16).take 5 = ["כי", "תהיין", "לאיש", "שתי", "נשים"] ∧
     (words.drop 41).take 4 = ["ואמר", "רחמנא", "כי", "תהיין"]) ∧
    (hits.length = 2 ∧ hits.getLast?.getD 0 + 2 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 35).take 3 = ["אהובה", "אהובה", "בנישואיה"] ∧
     (words.drop 38).take 3 = ["שנואה", "שנואה", "בנישואיה"]) ∧
    (hits.headD 0 < 35 ∧ 35 < 38 ∧ 38 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaTwoUnions
