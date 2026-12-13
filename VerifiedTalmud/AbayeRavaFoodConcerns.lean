import VerifiedTalmud.Catalog
/-! 13a:3. Two occurrences precede Abaye and a third follows Rava. Neither occurs inside Abaye’s intervention. Rava’s majority argument precedes the last mention, followed immediately by the timing qualification. -/
namespace Talmud.AbayeRavaFoodConcerns
open Catalog

def words : List String := ["וכי", "מרגילו", "אצלו", "מאי", "הוי", "אלא", "אימא", "שמא", "יאכילנו", "דברים", "טמאין", "אטו", "זב", "פרוש", "לאו", "דברים", "טמאין", "אכיל", "אמר", "אביי", "גזירה", "שמא", "יאכילנו", "דברים", "שאינן", "מתוקנין", "ורבא", "אמר", "רוב", "עמי", "הארץ", "מעשרין", "הן", "אלא", "שמא", "יהא", "רגיל", "אצלו", "ויאכילנו", "דברים", "טמאין", "בימי", "טהרתו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 2 = ["אמר", "אביי"] ∧
     (words.drop 23).take 3 = ["דברים", "שאינן", "מתוקנין"] ∧
     (words.drop 26).take 2 = ["ורבא", "אמר"]) ∧
    (hits.length = 3 ∧ hits[1]?.getD 0 < 18 ∧ 26 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 5 = ["רוב", "עמי", "הארץ", "מעשרין", "הן"] ∧
     (words.drop 41).take 2 = ["בימי", "טהרתו"]) ∧
    (28 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 + 2 = 41) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeRavaFoodConcerns
