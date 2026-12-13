import VerifiedTalmud.Catalog
/-! 94a:10. The noun for his flesh occurs once before Shmuel’s explanation and once after it begins. The second occurrence ends immediately before the attribution of the proverb. The first occurrence directly precedes Shmuel’s name. -/
namespace Talmud.JethroTwoReadingsOfVayihad
open Catalog

def words : List String := ["ויחד", "יתרו", "רב", "ושמואל", "רב", "אמר", "שהעביר", "חרב", "חדה", "על", "בשרו", "ושמואל", "אמר", "שנעשה", "חדודים", "חדודים", "כל", "בשרו", "אמר", "רב", "היינו", "דאמרי", "אינשי", "גיורא", "עד", "עשרה", "דרי", "לא", "תבזה", "ארמאי", "קמיה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 10).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 2 = ["ושמואל", "אמר"]) else
  if p = «yitro» then decide ((words.drop 1).take 1 = ["יתרו"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 4).take 2 = ["רב", "אמר"] ∧
     (words.drop 11).take 7 = ["ושמואל", "אמר", "שנעשה", "חדודים", "חדודים", "כל", "בשרו"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 11 ∧ 11 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 16).take 2 = ["כל", "בשרו"] ∧
     (words.drop 18).take 5 = ["אמר", "רב", "היינו", "דאמרי", "אינשי"]) ∧
    (hits.headD 0 + 1 = 11 ∧ hits.getLast?.getD 0 + 1 = 18) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JethroTwoReadingsOfVayihad
