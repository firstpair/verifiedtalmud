import VerifiedTalmud.Catalog
/-! 7a:8. Exactly two instances of the numeral one hundred frame the scriptural phrase in Shmuel’s response to Rav Yehudah. Neither occurrence belongs to the four-word biblical phrase itself. The last one stands immediately before the final word for disputes. -/
namespace Talmud.ShmuelHundredDisputes
open Catalog

def words : List String := ["ההוא", "דהוה", "קאמר", "ואזיל", "טוביה", "דשמע", "ואדיש", "חלפוה", "בישתיה", "מאה", "א\"ל", "שמואל", "לרב", "יהודה", "קרא", "כתיב", "פוטר", "מים", "ראשית", "מדון", "ריש", "מאה", "דיני"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 3 = ["חלפוה", "בישתיה", "מאה"] ∧
     (words.drop 20).take 3 = ["ריש", "מאה", "דיני"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 16 ∧ 18 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 4 = ["פוטר", "מים", "ראשית", "מדון"] ∧
     (words.drop 20).take 3 = ["ריש", "מאה", "דיני"]) ∧
    ((hits.filter fun i => 16 ≤ i && i ≤ 19) = [] ∧ hits.getLast?.getD 0 + 2 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelHundredDisputes
