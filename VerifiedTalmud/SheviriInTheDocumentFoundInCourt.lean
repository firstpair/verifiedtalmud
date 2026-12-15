import VerifiedTalmud.Catalog
/-! 20a:8. Venue identifies the presiding sage. The narrative stops before the content of his response. Check the consecutive location words in the document without assuming that the city name is unique. -/
namespace Talmud.SheviriInTheDocumentFoundInCourt
open Catalog

def words : List String := ["וכל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר:", "ההוא", "גיטא", "דאשתכח", "בי", "דינא", "דרב", "הונא", "דהוה", "כתיב", "ביה", "בשוירי", "מתא", "דעל", "רכיס", "נהרא", "אמר", "רב", "הונא"]

abbrev venue := «rav-huna»
abbrev locationWords := ["בשוירי", "מתא", "דעל", "רכיס", "נהרא"]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 22).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 7 = ["ההוא", "גיטא", "דאשתכח", "בי", "דינא", "דרב", "הונא"]) ∧
    (venue = «rav-huna» ∧ words.contains "גיטא" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 16).take 5 = ["בשוירי", "מתא", "דעל", "רכיס", "נהרא"]) ∧
    ((words.drop 16) = locationWords ++ ["אמר", "רב", "הונא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheviriInTheDocumentFoundInCourt
