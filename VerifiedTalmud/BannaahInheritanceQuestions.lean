import VerifiedTalmud.Catalog
/-! 58a:9. Count the formula for one of the sons in the three descriptions before Rabbi Bannaah is consulted. Read the nouns following each question in order. This verifies the count and order without assuming the interpretation of the symbols. -/
namespace Talmud.BannaahInheritanceQuestions
open Catalog

def words : List String := ["ההוא", "דאמר", "להו", "חביתא", "דעפרא", "לחד", "בראי", "חביתא", "דגרמי", "לחד", "בראי", "חביתא", "דאודרא", "לחד", "בראי", "לא", "הוו", "ידעי", "מאי", "קאמר", "להו", "אתו", "לקמיה", "דרבי", "בנאה", "אמר", "להו", "אית", "לכו", "ארעא", "אמרו", "ליה", "אין", "אית", "לכו", "חיותא", "אין", "אית", "לכו", "בסתרקי", "אין", "אי", "הכי", "הכי", "קאמר", "לכו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 5).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula

def requests := (List.range words.length).filter fun i => letters (words.getD i "") == letters "לכו" && letters (words.getD (i-1) "") == letters "אית"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-bannaah» then decide ((words.drop 24).take 1 = ["בנאה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-bannaah» = true ∧
     (words.drop 3).take 4 = ["חביתא", "דעפרא", "לחד", "בראי"] ∧
     (words.drop 7).take 4 = ["חביתא", "דגרמי", "לחד", "בראי"] ∧
     (words.drop 11).take 4 = ["חביתא", "דאודרא", "לחד", "בראי"]) ∧
    (hits.length = 3 ∧ hits.reverse.headD 0 < 24) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-bannaah» = true ∧
     (words.drop 27).take 3 = ["אית", "לכו", "ארעא"] ∧
     (words.drop 33).take 3 = ["אית", "לכו", "חיותא"] ∧
     (words.drop 37).take 3 = ["אית", "לכו", "בסתרקי"]) ∧
    (requests.length = hits.length ∧ requests.map (fun i => letters (words.getD (i+1) "")) = [letters "ארעא", letters "חיותא", letters "בסתרקי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BannaahInheritanceQuestions
