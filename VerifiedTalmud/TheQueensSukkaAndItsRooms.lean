import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2b:19. For the high sukka in Rabbi Yehuda’s account of Queen Helena, Rabbi Yoshiya’s report of Rav turns on walls ending below the roof. The continuation mentions ventilation. Compare with a size-only test. Rabba bar Rav Adda on 3a suggests small chambers. Test the possibility of a relevant small area within a large structure. The queen’s own seating is debated further. -/
namespace Talmud.TheQueensSukkaAndItsRooms
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "בשאין", "דפנות", "מגיעות", "לסכך", "מחלוקת", "דרכה", "של", "מלכה", "לישב", "בסוכה", "שאין", "דפנות", "מגיעות", "לסכך"]

def context2bp5 : List String := ["כמאן", "אזלא", "הא", "דאמר", "ר'", "יאשיה", "אמר", "רב", "מחלוקת", "בשאין", "דפנות", "מגיעות", "לסכך", "אבל", "דפנות", "מגיעות", "לסכך", "אפילו", "למעלה", "מעשרים", "אמה", "כשרה", "כמאן"]
def context2bp15 : List String := ["אמר", "רבי", "יהודה", "מעשה", "בהילני", "המלכה", "בלוד", "שהיתה", "סוכתה", "גבוהה", "מעשרים", "אמה", "והיו", "זקנים", "נכנסין", "ויוצאין", "לשם", "ולא", "אמרו", "לה", "דבר", "אמרו", "לו", "משם", "ראייה", "אשה", "היתה", "ופטורה", "מן", "הסוכה", "אמר", "להן", "והלא", "שבעה", "בנים", "הוו", "לה", "ועוד", "כל", "מעשיה", "לא", "עשתה", "אלא", "על", "פי", "חכמים"]
def context3ap1 : List String := ["משום", "אוירא", "אלא", "למאן", "דאמר", "בסוכה", "קטנה", "מחלוקת", "וכי", "דרכה", "של", "מלכה", "לישב", "בסוכה", "קטנה", "אמר", "רבה", "בר", "רב", "אדא", "לא", "נצרכה", "אלא", "לסוכה", "העשויה", "קיטוניות", "קיטוניות"]
def inDispute (wallTest gap small : Bool) := if wallTest then gap else small
def smallSpace (wholeSmall rooms : Bool) := wholeSmall || rooms
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((context2bp5.drop 4).take 2 = ["ר'", "יאשיה"]) else
  if p = «rav» then decide ((context2bp5.drop 6).take 2 = ["אמר", "רב"]) else
  if p = «queen-helena» then decide ((context2bp15.drop 4).take 2 = ["בהילני", "המלכה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context2bp15.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbah-b-rav-adda» then decide ((context3ap1.drop 15).take 5 = ["אמר", "רבה", "בר", "רב", "אדא"]) else
  false

theorem textualCase (gap : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rav» = true ∧
     inPassage «queen-helena» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 5 = ["בשאין", "דפנות", "מגיעות", "לסכך", "מחלוקת"] ∧
     (words.drop 7).take 9 = ["דרכה", "של", "מלכה", "לישב", "בסוכה", "שאין", "דפנות", "מגיעות", "לסכך"]) ∧
    (((context3ap1.drop 0).take 2 = ["משום", "אוירא"]) ∧ (inDispute true gap false ≠ inDispute false gap false ↔ gap = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases gap <;> decide

theorem consequence (wholeSmall rooms : Bool) :
    (inPassage «queen-helena» = true ∧
     inPassage «rabbah-b-rav-adda» = true ∧
     (words.drop 7).take 9 = ["דרכה", "של", "מלכה", "לישב", "בסוכה", "שאין", "דפנות", "מגיעות", "לסכך"]) ∧
    (((context3ap1.drop 20).take 7 = ["לא", "נצרכה", "אלא", "לסוכה", "העשויה", "קיטוניות", "קיטוניות"]) ∧ (smallSpace wholeSmall rooms ≠ wholeSmall ↔ wholeSmall = false ∧ rooms = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases wholeSmall <;> cases rooms <;> decide

end Talmud.TheQueensSukkaAndItsRooms
