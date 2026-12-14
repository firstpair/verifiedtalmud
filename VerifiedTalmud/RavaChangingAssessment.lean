import VerifiedTalmud.Catalog
/-! 105b:7. Count the exact expression for affection at the opening, in the divided assessment and in the final conditional. The transition to judging comes after the first use. The change from losing today to winning tomorrow precedes the last. -/
namespace Talmud.RavaChangingAssessment
open Catalog

def words : List String := ["אמר", "רבא", "מריש", "הוה", "אמינא", "הני", "בני", "מחוזא", "כולהו", "רחמו", "לי", "כיון", "דהואי", "דיינא", "אמינא", "מינייהו", "סנו", "לי", "ומינייהו", "רחמו", "לי", "כיון", "דחזאי", "דמאן", "דמיחייב", "ליה", "האידנא", "קא", "זכי", "למחר", "אמינא", "אם", "מרחם", "כולהו", "רחמו", "לי", "אי", "מסנו", "כולהו", "סנו", "לי"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["בני", "מחוזא", "כולהו", "רחמו", "לי"] ∧
     (words.drop 18).take 3 = ["ומינייהו", "רחמו", "לי"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 3 = ["כיון", "דהואי", "דיינא"] ∧
     (words.drop 23).take 7 = ["דמאן", "דמיחייב", "ליה", "האידנא", "קא", "זכי", "למחר"]) ∧
    ((hits.filter (· < 13)).length = 1 ∧ (hits.filter (· > 29)).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaChangingAssessment
