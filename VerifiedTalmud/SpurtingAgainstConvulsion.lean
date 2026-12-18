import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:14–15. The first flag marks blood spurting from the neck, the second a convulsion of foreleg or hind leg. For the Rabbis only the convulsion suffices. Spurting is not superior to the convulsion the Rabbis require; the model ranks a convulsion above spurting. -/
namespace Talmud.SpurtingAgainstConvulsion
open Catalog

def paragraph14 : List String := ["אמר", "רבינא", "אמר", "לי", "סמא", "בר", "חילקאי", "אקשי", "בה", "אבוה", "דבר", "אבוברם", "ואמרי", "לה", "אחוה", "דבר", "אבוברם", "ומדרבנן", "מי", "עדיף", "והא", "תנן", "וחכמים", "אומרים", "עד", "שתפרכס", "או", "ביד", "או", "ברגל"]
def paragraph15 : List String := ["רבנן", "אהייא", "קיימו", "אילימא", "אדר\"ג", "כיון", "שפירכסה", "מיבעי", "ליה"]

def words : List String := paragraph14 ++ paragraph15
abbrev validByRabbis (spurted convulsed : Bool) := convulsed
abbrev strength (spurted convulsed : Bool) : Nat := (if convulsed then 2 else 0) + (if spurted then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «samma-b-hilkai» then decide ((words.drop 4).take 3 = ["סמא", "בר", "חילקאי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((paragraph15.drop 4).take 1 = ["אדר\"ג"]) else
  false

theorem textualCase  :
    (participant «rabban-gamliel» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «samma-b-hilkai» = true ∧
     (words.drop 24).take 6 = ["עד", "שתפרכס", "או", "ביד", "או", "ברגל"]) ∧
    (validByRabbis true false = false ∧ validByRabbis false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabban-gamliel» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «samma-b-hilkai» = true ∧
     (words.drop 17).take 3 = ["ומדרבנן", "מי", "עדיף"]) ∧
    (strength true false < strength false true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpurtingAgainstConvulsion
