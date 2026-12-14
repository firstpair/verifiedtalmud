import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:5. Record the visit as stated. The flag marks boiled liver. -/
namespace Talmud.BoiledLiverDeclined
open Catalog

def words : List String := ["רב", "בר", "שבא", "איקלע", "לבי", "רב", "נחמן", "אייתו", "ליה", "כבדא", "שליקא", "ולא", "אכל", "אמרו", "ליה", "בר", "בי", "רב", "דלגיו", "לא", "אכיל", "ומנו", "רב", "בר", "שבא", "אמר", "להו", "רב", "נחמן", "גאמו", "לשבא"]

abbrev visited (p : Person) : Option Person := if p = «rav-bar-sheva» then some «rav-nachman-b-yaakov» else none
abbrev ate (boiledLiver : Bool) := !boiledLiver

def inPassage (p : Person) : Bool :=
  if p = «rav-bar-sheva» then decide ((words.drop 0).take 3 = ["רב", "בר", "שבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-bar-sheva» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 7 = ["רב", "בר", "שבא", "איקלע", "לבי", "רב", "נחמן"]) ∧
    (visited «rav-bar-sheva» = some «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-bar-sheva» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 6 = ["אייתו", "ליה", "כבדא", "שליקא", "ולא", "אכל"]) ∧
    (ate true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoiledLiverDeclined
