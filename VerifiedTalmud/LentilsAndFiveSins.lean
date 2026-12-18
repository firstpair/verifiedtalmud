import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 16b:12–13. An egg is taken to have no opening but not to roll like a lentil. The third flag selects the first explanation. Count one for each item in his list. -/
namespace Talmud.LentilsAndFiveSins
open Catalog

def paragraph12 : List String := ["[ומ\"ש", "של", "עדשים]", "אמרי", "במערבא", "משמיה", "דרבה", "בר", "מרי", "מה", "עדשה", "זו", "אין", "לה", "פה", "אף", "אבל", "אין", "לו", "פה", "דבר", "אחר", "מה", "עדשה", "זו", "מגולגלת", "אף", "אבילות", "מגלגלת", "ומחזרת", "על", "באי", "העולם", "מאי", "בינייהו", "איכא", "בינייהו", "לנחומי", "בביעי"]
def paragraph13 : List String := ["אמר", "רבי", "יוחנן", "חמש", "עבירות", "עבר", "אותו", "רשע", "באותו", "היום", "בא", "על", "נערה", "מאורסה", "והרג", "את", "הנפש", "וכפר", "בעיקר", "וכפר", "בתחיית", "המתים", "ושט", "את", "הבכורה"]

def words : List String := paragraph12 ++ paragraph13
abbrev suits (noMouth round firstReason : Bool) := if firstReason then noMouth else round

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbah-b-mari» then decide ((paragraph12.drop 6).take 3 = ["דרבה", "בר", "מרי"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rabbah-b-mari» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 11 = ["מה", "עדשה", "זו", "אין", "לה", "פה", "אף", "אבל", "אין", "לו", "פה"] ∧
     (words.drop 37).take 2 = ["לנחומי", "בביעי"]) ∧
    (suits true false r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    (participant «rabbah-b-mari» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 2 = ["חמש", "עבירות"]) ∧
    (n = 1 + 1 + 1 + 1 + 1 → n = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LentilsAndFiveSins
