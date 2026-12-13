import VerifiedTalmud.Catalog
/-! 31b:2. The report opens with Abahu as speaker and returns to him in the account of his arrival. The clause about Avimi’s sons lies between the two exact names. In the final six words the affirmative occurs twice in succession. Its second occurrence is immediately followed by the three-word expression of duration. -/
namespace Talmud.AbahuAndAvimiAtTheDoor
open Catalog

def words : List String := ["אמר", "רבי", "אבהו", "כגון", "אבימי", "ברי", "קיים", "מצות", "כיבוד", "חמשה", "בני", "סמכי", "הוה", "ליה", "לאבימי", "בחיי", "אביו", "וכי", "הוה", "אתא", "רבי", "אבהו", "קרי", "אבבא", "רהיט", "ואזיל", "ופתח", "ליה", "ואמר", "אין", "אין", "עד", "דמטאי", "התם"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 1).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  if p = «avimi-b-abbahu» then decide ((words.drop 4).take 2 = ["אבימי", "ברי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     (words.drop 3).take 3 = ["כגון", "אבימי", "ברי"] ∧
     (words.drop 9).take 3 = ["חמשה", "בני", "סמכי"] ∧
     (words.drop 17).take 5 = ["וכי", "הוה", "אתא", "רבי", "אבהו"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 9 ∧ 9 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     (words.drop 22).take 2 = ["קרי", "אבבא"] ∧
     (words.drop 24).take 4 = ["רהיט", "ואזיל", "ופתח", "ליה"] ∧
     (words.drop 28).take 6 = ["ואמר", "אין", "אין", "עד", "דמטאי", "התם"]) ∧
    (let a := (words.drop 28).take 6; a[1]? = a[2]? ∧ a[2]? ≠ a[3]? ∧ words.drop (28 + 3) = a.drop 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbahuAndAvimiAtTheDoor
