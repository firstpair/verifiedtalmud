import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9a:7–10. Rabbi Ḥanina Ḥoza’a’s presumption makes the tithing certain, so certainty meets certainty. Rabbi Oshaya allows bringing grain in with its chaff so that it is exempt, so the produce may never have been liable: doubt meets doubt. -/
namespace Talmud.StorehouseOfADeadHaver
open Catalog

def paragraph7 : List String := ["ואין", "ספק", "מוציא", "מידי", "ודאי", "והא", "תניא", "חבר", "שמת", "והניח", "מגורה", "מליאה", "פירות", "ואפילו", "הן", "בני", "יומן", "הרי", "הן", "בחזקת", "מתוקנין", "והא", "הכא", "דודאי", "טבילי", "הני", "פירי", "וספק", "מעושרין", "וספק", "לא", "מעושרין", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי"]
def paragraph8 : List String := ["התם", "ודאי", "וודאי", "הוא", "דודאי", "מעשרי", "כדר'", "חנינא", "חוזאה", "דא\"ר", "חנינא", "חוזאה", "חזקה", "על", "חבר", "שאין", "מוציא", "מתחת", "ידו", "דבר", "שאינו", "מתוקן"]
def paragraph9 : List String := ["ואי", "בעית", "אימא", "ספק", "וספק", "הוא", "דילמא", "מעיקר'", "אימור", "דלא", "טבילי", "כר'", "אושעיא"]
def paragraph10 : List String := ["דא\"ר", "אושעיא", "מערים", "אדם", "על", "תבואתו", "ומכניסה", "במוץ", "שלה", "כדי", "שתהא", "בהמתו", "אוכלת", "ופטורה", "מן", "המעשר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev presumedFit (certainlyUntithedAtFirst haverSurelyTithes : Bool) := haverSurelyTithes || !certainlyUntithedAtFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-hanina-of-hozaa» then decide ((words.drop 47).take 3 = ["חנינא", "חוזאה", "חזקה"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 73).take 2 = ["אושעיא", "מערים"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-hanina-of-hozaa» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 7).take 6 = ["חבר", "שמת", "והניח", "מגורה", "מליאה", "פירות"] ∧
     (words.drop 49).take 10 = ["חזקה", "על", "חבר", "שאין", "מוציא", "מתחת", "ידו", "דבר", "שאינו", "מתוקן"]) ∧
    (presumedFit u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-hanina-of-hozaa» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 67).take 3 = ["אימור", "דלא", "טבילי"] ∧
     (words.drop 81).take 7 = ["כדי", "שתהא", "בהמתו", "אוכלת", "ופטורה", "מן", "המעשר"]) ∧
    (presumedFit u false = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.StorehouseOfADeadHaver
