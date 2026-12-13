import VerifiedTalmud.Catalog
/-! 84b:17–18. The identical four-word name occurs twice. The transition marker falls after the earlier report of support and before the attribution of the later reply. Both three-word descriptions of descent start with the same two words. Only their last terms differ. -/
namespace Talmud.RabbiAndElazarBeforeAndAfterTheChange
open Catalog

def paragraph17 : List String := ["עד", "ההוא", "יומא", "כי", "הוה", "אמר", "רבי", "מילתא", "הוה", "מסייע", "ליה", "רבי", "אלעזר", "ברבי", "שמעון", "מכאן", "ואילך", "כי", "הוה", "אמר", "רבי", "יש", "לי", "להשיב", "אמר", "ליה", "רבי", "אלעזר", "ברבי", "שמעון", "כך", "וכך", "יש", "לך", "להשיב", "זו", "היא", "תשובתך", "השתא", "היקפתנו", "תשובות", "חבילות", "שאין", "בהן", "ממש"]
def paragraph18 : List String := ["חלש", "דעתיה", "דרבי", "אתא", "א\"ל", "לאבוה", "אמר", "ליה", "בני", "אל", "ירע", "לך", "שהוא", "ארי", "בן", "ארי", "ואתה", "ארי", "בן", "שועל"]

def words : List String := paragraph17 ++ paragraph18
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 11).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 12).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  if p = «rabi» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "מילתא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["עד", "ההוא", "יומא"] ∧
     (words.drop 8).take 3 = ["הוה", "מסייע", "ליה"] ∧
     (words.drop 15).take 2 = ["מכאן", "ואילך"] ∧
     (words.drop 35).take 3 = ["זו", "היא", "תשובתך"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 4 ≤ 15 ∧ 15 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 45).take 3 = ["חלש", "דעתיה", "דרבי"] ∧
     (words.drop 58).take 3 = ["ארי", "בן", "ארי"] ∧
     (words.drop 62).take 3 = ["ארי", "בן", "שועל"]) ∧
    (let a := (words.drop 58).take 3; let b := (words.drop 62).take 3; a.take 2 = b.take 2 ∧ a.getLast? ≠ b.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiAndElazarBeforeAndAfterTheChange
