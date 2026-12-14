import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41b:3–4. A true flag marks the illness called burdam. A true flag marks treatment of the person’s body, a false flag treatment of his animal. Rav adds that advice about a remedy for the animal is still allowed, which this flag does not cover. -/
namespace Talmud.BurdamAndAnimalRemedy
open Catalog

def paragraph3 : List String := ["א\"ר", "יוחנן", "בורדם", "אין", "מבקרים", "ואין", "מזכירין", "שמו", "מ\"ט", "א\"ר", "אלעזר", "מפני", "שהוא", "כמעיין", "הנובע", "וא\"ר", "אלעזר", "למה", "נקרא", "שמו", "בורדם", "שהוא", "כמעיין", "הנובע:"]
def paragraph4 : List String := ["ומרפאהו", "רפואת", "הנפש", "כו':", "היכי", "קתני", "אילימא", "דרפואת", "נפש", "בחנם", "רפואת", "ממון", "בשכר", "ליתני", "הכי", "מרפאהו", "בחנם", "אבל", "לא", "בשכר", "אלא", "רפואת", "נפש", "גופו", "רפואת", "ממון", "בהמתו", "א\"ר", "זוטרא", "בר", "טוביה", "אמר", "רב", "אבל", "אומר", "לו", "סם", "פלוני", "יפה", "לה", "סם", "פלוני", "רע", "לה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev visited (burdam : Bool) := !burdam
abbrev mayHeal (body : Bool) := body

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 52).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 55).take 3 = ["אמר", "רב", "אבל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["בורדם", "אין", "מבקרים", "ואין", "מזכירין", "שמו"]) ∧
    (visited b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 6 = ["רפואת", "נפש", "גופו", "רפואת", "ממון", "בהמתו"] ∧
     (words.drop 60).take 8 = ["סם", "פלוני", "יפה", "לה", "סם", "פלוני", "רע", "לה:"]) ∧
    (mayHeal b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BurdamAndAnimalRemedy
