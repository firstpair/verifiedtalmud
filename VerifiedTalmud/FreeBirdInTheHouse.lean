import VerifiedTalmud.Catalog
/-! 106b:4–5. The mishna speaks of a free bird; without a house the result depends only on the closet. Rabba bar Rav Huna explains that the mishna speaks of a free bird, which lives in a house as in a field. -/
namespace Talmud.FreeBirdInTheHouse
open Catalog

def paragraph4 : List String := ["אלא", "עופות", "אעופות", "קשיא", "וכי", "תימא", "עופות", "אעופות", "נמי", "לא", "קשיא", "הא", "ביבר", "מקורה", "הא", "ביבר", "שאינו", "מקורה", "והא", "בית", "דמקורה", "הוא", "ובין", "לרבי", "יהודה", "ובין", "לרבנן", "צפור", "למגדל", "אין", "לבית", "לא"]
def paragraph5 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "הכא", "בצפור", "דרור", "עסקינן", "לפי", "שאינה", "מקבלת", "מרות", "דתנא", "דבי", "ר'", "ישמעאל", "למה", "נקרא", "שמה", "צפור", "דרור", "מפני", "שדרה", "בבית", "כבשדה", "השתא", "דאתית", "להכי", "חיה", "אחיה", "נמי", "לא", "קשיא", "הא", "בביבר", "גדול", "הא", "בביבר", "קטן"]

def words : List String := paragraph4 ++ paragraph5
abbrev birdTrapped (inCloset inHouse freeBird : Bool) := inCloset || (inHouse && !freeBird)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 33).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (c f : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 5 = ["צפור", "למגדל", "אין", "לבית", "לא"]) ∧
    (birdTrapped c false f = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 54).take 4 = ["מפני", "שדרה", "בבית", "כבשדה"]) ∧
    (birdTrapped false true f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FreeBirdInTheHouse
