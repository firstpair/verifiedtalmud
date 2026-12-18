import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85b:17–18. A true flag marks a house in the courtyard. A gatehouse, portico or balcony does not qualify. The flag records that the owner keeps a holding in the place, as in the courtyard of Bonyas. -/
namespace Talmud.EruvPlaceAndHolding
open Catalog

def paragraph17 : List String := ["אמר", "ליה", "אביי", "לרבה", "תניא", "דמסייע", "לך", "עירובי", "חצירות", "בחצר", "ושיתופי", "מבואות", "במבוי", "והוינן", "בה", "עירובי", "חצירות", "בחצר", "והתנן", "הנותן", "את", "עירובו", "בבית", "שער", "אכסדרה", "ומרפסת", "אינו", "עירוב", "אימא", "עירובי", "חצירות", "בבית", "שבחצר", "שיתופי", "מבואות", "בחצר", "שבמבוי:"]
def paragraph18 : List String := ["רבי", "יהודה", "אומר", "אם", "יש", "שם", "תפיסת", "יד", "וכו':", "היכי", "דמי", "תפיסת", "יד", "כגון", "חצירו", "של", "בונייס"]

def words : List String := paragraph17 ++ paragraph18
abbrev validPlace (house : Bool) := house
abbrev restricts (holding : Bool) := !holding

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 3 = ["רבי", "יהודה", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «bonyas» then decide ((paragraph18.drop 16).take 1 = ["בונייס"]) else
  false

theorem textualCase (h : Bool) :
    (participant «bonyas» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 8 = ["עירובי", "חצירות", "בבית", "שבחצר", "שיתופי", "מבואות", "בחצר", "שבמבוי:"]) ∧
    (validPlace h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (participant «bonyas» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 46).take 8 = ["היכי", "דמי", "תפיסת", "יד", "כגון", "חצירו", "של", "בונייס"]) ∧
    (restricts h = false ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EruvPlaceAndHolding
