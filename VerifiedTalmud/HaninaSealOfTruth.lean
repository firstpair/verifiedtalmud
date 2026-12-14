import VerifiedTalmud.Catalog
/-! 64a:4–5. Locate truth at the end of the narrative and at the end of the comment. The note precedes the first occurrence. The seal analogy appears only after the first occurrence. -/
namespace Talmud.HaninaSealOfTruth
open Catalog

def paragraph4 : List String := ["יתבו", "תלתא", "יומא", "בתעניתא", "בעו", "רחמי", "נפל", "להו", "פיתקא", "מרקיעא", "דהוה", "כתיב", "בה", "אמת"]
def paragraph5 : List String := ["אמר", "רבי", "חנינא", "שמע", "מינה", "חותמו", "של", "הקדוש", "ברוך", "הוא", "אמת"]

def words : List String := paragraph4 ++ paragraph5
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 13).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 16).take 1 = ["חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 10).take 4 = ["דהוה", "כתיב", "בה", "אמת"] ∧
     (words.drop 19).take 6 = ["חותמו", "של", "הקדוש", "ברוך", "הוא", "אמת"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 1 = 14 ∧ hits.reverse.headD 0 + 1 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 8).take 2 = ["פיתקא", "מרקיעא"] ∧
     (words.drop 17).take 3 = ["שמע", "מינה", "חותמו"]) ∧
    (8 < hits.headD 0 ∧ hits.headD 0 < 19 ∧ 19 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaninaSealOfTruth
