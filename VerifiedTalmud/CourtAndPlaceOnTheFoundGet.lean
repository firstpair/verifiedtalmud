import VerifiedTalmud.Catalog
/-! 18a:13. Distinguish the authority under discussion from the court named in the narrative. Preserve the town and river as a single identifying clause without assuming they are unique. -/
namespace Talmud.CourtAndPlaceOnTheFoundGet
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "קשיא", "דרבה", "אדרבה", "דההוא", "גיטא", "דאשתכח", "בי", "דינא", "דרב", "הונא", "דהוה", "כתוב", "ביה", "בשוירי", "מתא", "דעל", "רכיס", "נהרא", "אמר", "רב", "הונא"]

abbrev court := (words.drop 10).take 4
abbrev address := (words.drop 17).take 5

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 1 = ["דרבה"]) else
  if p = «rav-huna» then decide ((words.drop 23).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 3 = ["קשיא", "דרבה", "אדרבה"] ∧
     (words.drop 8).take 6 = ["גיטא", "דאשתכח", "בי", "דינא", "דרב", "הונא"]) ∧
    (court = ["בי","דינא","דרב","הונא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 14).take 8 = ["דהוה", "כתוב", "ביה", "בשוירי", "מתא", "דעל", "רכיס", "נהרא"]) ∧
    (address = ["בשוירי","מתא","דעל","רכיס","נהרא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtAndPlaceOnTheFoundGet
