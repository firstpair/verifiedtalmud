import VerifiedTalmud.Catalog
/-! 16a:1–2. From the floor of the Sanctuary, including Shiloh, Nob, Gibeon and the Eternal House: four places. By a fortiori: the verse did not distinguish between sanctuaries for lighter impurity, so all the more for a married woman’s graver impurity; the verse then teaches only that he may not bring dust from his own basket. Isi ben Menaḥem has no catalog entry and is left unnamed. -/
namespace Talmud.FourSanctuariesAndTheSotaDust
open Catalog

def paragraph1 : List String := ["שילה", "נוב", "וגבעון", "ובית", "עולמים"]
def paragraph2 : List String := ["איסי", "בן", "מנחם", "אומר", "אינו", "צריך", "ומה", "בטומאה", "קלה", "לא", "חלק", "הכתוב", "בטומאת", "אשת", "איש", "חמורה", "לא", "כ\"ש", "א\"כ", "מה", "ת\"ל", "בקרקע", "המשכן", "שלא", "יביא", "מתוך", "קופתו"]

def words : List String := paragraph1 ++ paragraph2
abbrev places : List String := ["Shiloh", "Nob", "Gibeon", "the Eternal House"]
abbrev needsVerse (lighterUndivided graverCase : Bool) : Bool := !(lighterUndivided && graverCase)

theorem textualCase  :
    ((words.drop 0).take 5 = ["שילה", "נוב", "וגבעון", "ובית", "עולמים"]) ∧
    (places.length = 4 ∧ places.getLast? = some "the Eternal House") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 11).take 6 = ["ומה", "בטומאה", "קלה", "לא", "חלק", "הכתוב"]) ∧
    (needsVerse true true = false ∧ needsVerse false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FourSanctuariesAndTheSotaDust
