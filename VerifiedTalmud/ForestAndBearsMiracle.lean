import VerifiedTalmud.Catalog
/-! 47a:1. The flags mark whether the forest and the bears existed beforehand. Rav and Shmuel disagree; the Gemara does not say which holds which view. On the first view the forest existed and only the bears were new. On the second view neither the forest nor the bears existed, so two miracles occurred. -/
namespace Talmud.ForestAndBearsMiracle
open Catalog

def words : List String := ["רב", "ושמואל", "חד", "אמר", "נס", "וחד", "אמר", "נס", "בתוך", "נס", "מאן", "דאמר", "נס", "יער", "הוה", "דובים", "לא", "הוו", "מ\"ד", "נס", "בתוך", "נס", "לא", "יער", "הוה", "ולא", "דובים", "הוו", "וליהוי", "דובים", "ולא", "ליהוי", "יער", "דבעיתי"]

abbrev miracles (forestExisted bearsExisted : Bool) : Nat := (if forestExisted then 0 else 1) + (if bearsExisted then 0 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 8 = ["מאן", "דאמר", "נס", "יער", "הוה", "דובים", "לא", "הוו"]) ∧
    (miracles true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 6 = ["לא", "יער", "הוה", "ולא", "דובים", "הוו"]) ∧
    (miracles false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForestAndBearsMiracle
