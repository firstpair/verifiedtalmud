import VerifiedTalmud.Catalog
/-! 7a:10–11. The first introduces folly and the second introduces sin. The verb forms are distinct. The first proof for the second consequence follows both introductions and precedes the alternative. -/
namespace Talmud.YoseSolitaryStudyVerses
open Catalog

def paragraph10 : List String := ["והיינו", "דאמר", "רבי", "יוסי", "בר", "חנינא", "מאי", "דכתיב", "(ירמיהו", "נ,", "לו)", "חרב", "אל", "הבדים", "ונואלו", "חרב", "על", "שונאיהן", "של", "תלמידי", "חכמים", "שעוסקין", "בד", "בבד", "בתורה", "ולא", "עוד", "אלא", "שמטפשין", "שנאמר", "ונואלו"]
def paragraph11 : List String := ["ולא", "עוד", "אלא", "שחוטאין", "כתיב", "הכא", "ונואלו", "וכתיב", "התם", "(במדבר", "יב,", "יא)", "אשר", "נואלנו", "ואשר", "חטאנו", "ואיבעית", "אימא", "מהכא", "(ישעיהו", "יט,", "יג)", "נואלו", "שרי", "צוען", "[וגו']", "והתעו", "את", "מצרים"]

def words : List String := paragraph10 ++ paragraph11
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 25).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 2).take 4 = ["רבי", "יוסי", "בר", "חנינא"] ∧
     (words.drop 25).take 4 = ["ולא", "עוד", "אלא", "שמטפשין"] ∧
     (words.drop 31).take 4 = ["ולא", "עוד", "אלא", "שחוטאין"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 3 = 28 ∧ hits.getLast?.getD 0 + 3 = 34) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 29).take 2 = ["שנאמר", "ונואלו"] ∧
     (words.drop 43).take 4 = ["אשר", "נואלנו", "ואשר", "חטאנו"] ∧
     (words.drop 47).take 3 = ["ואיבעית", "אימא", "מהכא"]) ∧
    (29 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 43 ∧ 43 < 47) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseSolitaryStudyVerses
