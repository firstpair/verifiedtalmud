import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30a:9–10. A snake carried water and poured it into the jug of diluted wine until the wine rose to the cover, and then drank. The first flag is that the snake diluted the wine itself; the second that the wine is diluted. A snake drinks wine that it diluted itself, but not wine diluted by others; undiluted wine it drinks in any case. -/
namespace Talmud.SnakeThatDilutedItsOwnWine
open Catalog

def paragraph9 : List String := ["ואמזיגא", "לא", "מסר", "נפשיה", "והא", "רבי", "ינאי", "הוה", "בי", "עכבורי", "ואמרי", "ליה", "בר", "הדיא", "הוה", "בי", "עכבורי", "הוו", "יתבי", "והוו", "קא", "שתו", "חמרא", "מזיגא", "פש", "להו", "חמרא", "בכובא", "וצרונהי", "בפרונקא", "וחזיא", "לההוא", "חיויא", "דשקיל", "מיא", "ורמא", "בכובא", "עד", "דמלא", "בכובא", "וסליק", "חמרא", "עילויה", "פרונקא", "ושתי"]
def paragraph10 : List String := ["אמרי", "דמזיג", "איהו", "שתי", "דמזיגי", "אחריני", "לא", "שתי"]

def words : List String := paragraph9 ++ paragraph10
abbrev drinks (dilutedByItself diluted : Bool) : Bool := !diluted || dilutedByItself

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 5).take 2 = ["רבי", "ינאי"]) else
  if p = «bar-hedya» then decide ((words.drop 12).take 2 = ["בר", "הדיא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «bar-hedya» = true ∧
     (words.drop 30).take 7 = ["וחזיא", "לההוא", "חיויא", "דשקיל", "מיא", "ורמא", "בכובא"]) ∧
    (drinks true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «bar-hedya» = true ∧
     (words.drop 49).take 4 = ["דמזיגי", "אחריני", "לא", "שתי"]) ∧
    (drinks false true = false ∧ drinks s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SnakeThatDilutedItsOwnWine
