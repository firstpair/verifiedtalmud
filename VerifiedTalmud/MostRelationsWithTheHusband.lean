import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:4–6. The first flag marks the ordinary case, where most relations are with the husband. Whether the husband’s guarding still holds. The Gemara leaves the question unresolved, so the flag stays open. -/
namespace Talmud.MostRelationsWithTheHusband
open Catalog

def paragraph4 : List String := ["והלכתא", "ישא", "אדם", "בת", "דומה", "ואל", "ישא", "דומה", "דתני", "רב", "תחליפא", "בר", "מערבא", "קמיה", "דר'", "אבהו", "אשה", "מזנה", "בניה", "כשרין", "רוב", "בעילות", "אחר", "הבעל"]
def paragraph5 : List String := ["בעי", "רב", "עמרם", "היתה", "פרוצה", "ביותר", "מהו", "אליבא", "דמ\"ד", "אין", "אשה", "מתעברת", "אלא", "סמוך", "לווסתה", "לא", "תיבעי", "לך", "דלא", "ידע", "בה", "ולא", "מנטר", "לה"]
def paragraph6 : List String := ["כי", "תיבעי", "לך", "אליבא", "דמ\"ד", "אין", "אשה", "מתעברת", "אלא", "סמוך", "לטבילתה", "מאי", "כיון", "דידע", "בה", "נטורי", "מנטר", "לה", "או", "דלמא", "כיון", "דפרוצה", "ביותר", "לא", "תיקו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fit (ordinary guarded : Bool) := ordinary || guarded

def inPassage (p : Person) : Bool :=
  if p = «rav-tahlifa-b-maarava» then decide ((words.drop 9).take 4 = ["רב", "תחליפא", "בר", "מערבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 13).take 3 = ["קמיה", "דר'", "אבהו"]) else
  if p = «rav-amram» then decide ((words.drop 24).take 3 = ["בעי", "רב", "עמרם"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 20).take 4 = ["רוב", "בעילות", "אחר", "הבעל"]) ∧
    (fit true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-tahlifa-b-maarava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 68).take 4 = ["כיון", "דפרוצה", "ביותר", "לא"]) ∧
    (fit false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MostRelationsWithTheHusband
