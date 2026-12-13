import VerifiedTalmud.Catalog
/-! 36a:7. Scan the entire exchange. The form with vav occurs three times, including the cited phrase about bread. All occurrences of the fuller form lie between the shorter spelling and Shmuel’s verb of answering. -/
namespace Talmud.ThreeOniReadings
open Catalog

def words : List String := ["ור'", "יוסי", "הגלילי", "מי", "קרינן", "עני", "עוני", "קרינן", "ור'", "עקיבא", "האי", "דקרינן", "ביה", "עוני", "כדשמואל", "דאמר", "שמואל", "לחם", "עוני", "לחם", "שעונין", "עליו", "דברים", "הרבה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 6).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["עקיבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 5 = ["מי", "קרינן", "עני", "עוני", "קרינן"] ∧
     (words.drop 10).take 4 = ["האי", "דקרינן", "ביה", "עוני"] ∧
     (words.drop 17).take 2 = ["לחם", "עוני"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 1 = ["עני"] ∧
     (words.drop 19).take 5 = ["לחם", "שעונין", "עליו", "דברים", "הרבה"]) ∧
    (hits.all (fun i => 5 < i && i < 20) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOniReadings
