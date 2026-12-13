import VerifiedTalmud.Catalog
/-! 124a:12. The expression for moving from sun to shade occurs twice. The objection involving meat separates the two occurrences. Both replies start with the same word and end with the same two. The intervening two words of the question become a single word in the second response. -/
namespace Talmud.AbayeAndTheTwoMovesIntoShade
open Catalog

def words : List String := ["איתיביה", "אביי", "לרבא", "מדוכה", "אם", "יש", "בה", "שום", "מטלטלין", "אותה", "ואם", "לאו", "אין", "מטלטלין", "אותה", "הכא", "במאי", "עסקינן", "מחמה", "לצל", "איתיביה", "ושוין", "שאם", "קיצב", "עליו", "בשר", "שאסור", "לטלטלו", "הכא", "נמי", "מחמה", "לצל"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 18).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 2).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["מדוכה", "אם", "יש", "בה", "שום"] ∧
     (words.drop 15).take 5 = ["הכא", "במאי", "עסקינן", "מחמה", "לצל"] ∧
     (words.drop 23).take 3 = ["קיצב", "עליו", "בשר"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 2 < 23 ∧ 23 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 5 = ["הכא", "במאי", "עסקינן", "מחמה", "לצל"] ∧
     (words.drop 28).take 4 = ["הכא", "נמי", "מחמה", "לצל"]) ∧
    (let x := (words.drop 15).take 5; let y := (words.drop 28).take 4; x.head? = y.head? ∧ x.drop 3 = y.drop 2 ∧ x.length = y.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeAndTheTwoMovesIntoShade
