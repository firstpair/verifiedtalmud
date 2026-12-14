import VerifiedTalmud.Catalog
/-! 32a:16. Read the next word after each occurrence in order of attribution, Rav before Shmuel. Both words begin with bet. Dropping that letter distinguishes Torah from gold. -/
namespace Talmud.RavShmuelReadings
open Catalog

def words : List String := ["וירק", "את", "חניכיו", "ילידי", "ביתו", "(בראשית", "יד,", "יד)", "רב", "אמר", "שהוריקן", "בתורה", "ושמואל", "אמר", "שהוריקן", "בזהב"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula

def complements := hits.map fun i => letters (words.getD (i+2) "")

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["רב", "אמר", "שהוריקן", "בתורה"] ∧
     (words.drop 12).take 4 = ["ושמואל", "אמר", "שהוריקן", "בזהב"]) ∧
    (complements = [letters "בתורה", letters "בזהב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["וירק", "את", "חניכיו", "ילידי", "ביתו"]) ∧
    (complements.map (fun w => w.drop 1) = [letters "תורה", letters "זהב"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavShmuelReadings
