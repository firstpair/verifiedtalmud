import VerifiedTalmud.Catalog
/-! 2b:8. Use the shared epoch argued from Rav Pappa’s analogy. Sihon establishes the order of Aaron’s death and Moses’ address. Number months from Nisan within this cycle. A boundary after month five and through month eleven would change the year number. For Rabbi Yoḥanan’s comparison of Solomon’s reign with the Exodus, restrict the alternatives to Nisan and Tishrei. The pair of dates does not uniquely determine a start among all months. -/
namespace Talmud.TheFifthMonthAndTheEleventh
open Catalog

def words : List String := ["ויציאת", "מצרים", "גופה", "מנלן", "דמניסן", "מנינן", "דילמא", "מתשרי", "מנינן"]
def context2bp7 : List String := ["א\"ר", "יוחנן", "מנין", "למלכים", "שאין", "מונין", "להם", "אלא", "מניסן", "שנאמר", "(מלכים", "א", "ו,", "א)", "ויהי", "בשמונים", "שנה", "וארבע", "מאות", "שנה", "לצאת", "בני", "ישראל", "מארץ", "מצרים", "בשנה", "הרביעית", "בחדש", "זיו", "הוא", "החדש", "השני", "למלך", "שלמה", "על", "ישראל", "מקיש", "מלכות", "שלמה", "ליציאת", "מצרים", "מה", "יציאת", "מצרים", "מניסן", "אף", "מלכות", "שלמה", "מניסן"]
def context2bp9 : List String := ["לא", "סלקא", "דעתך", "דכתיב", "(במדבר", "לג,", "לח)", "ויעל", "אהרן", "הכהן", "אל", "הר", "ההר", "על", "פי", "ה'", "וימת", "שם", "בשנת", "הארבעים", "לצאת", "בני", "ישראל", "מארץ", "מצרים", "בחדש", "החמישי", "באחד", "לחדש", "וכתיב", "(דברים", "א,", "ג)", "ויהי", "בארבעים", "שנה", "בעשתי", "עשר", "חדש", "באחד", "לחדש", "דבר", "משה", "וגו'", "מדקאי", "באב", "וקרי", "לה", "שנת", "ארבעים", "וקאי", "בשבט", "וקרי", "לה", "שנת", "ארבעים", "מכלל", "דר\"ה", "לאו", "תשרי", "הוא"]
def context2bp11 : List String := ["כדאמר", "רב", "פפא", "שנת", "עשרים", "שנת", "עשרים", "לגזרה", "שוה", "הכא", "נמי", "שנת", "ארבעים", "שנת", "ארבעים", "לגזרה", "שוה", "מה", "כאן", "ליציאת", "מצרים", "אף", "כאן", "ליציאת", "מצרים"]
def context2bp13 : List String := ["לא", "ס\"ד", "דכתיב", "(דברים", "א,", "ד)", "אחרי", "הכותו", "את", "סיחון", "וכי", "נח", "נפשיה", "דאהרן", "אכתי", "הוה", "סיחון", "קיים", "דכתיב"]


def yearIndex (base boundary month : Nat) :=
  if boundary ≤ month then base+1 else base

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context2bp7.drop 1).take 2 = ["יוחנן", "מנין"]) else
  if p = «king-solomon» then decide ((context2bp7.drop 32).take 2 = ["למלך", "שלמה"]) else
  if p = «aaron» then decide ((context2bp9.drop 8).take 2 = ["אהרן", "הכהן"]) else
  if p = «moses» then decide ((context2bp9.drop 41).take 2 = ["דבר", "משה"]) else
  if p = «rav-pappa» then decide ((context2bp11.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «sichon1» then decide ((context2bp13.drop 7).take 3 = ["הכותו", "את", "סיחון"]) else
  false

theorem separatingBoundary (y b : Nat) :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «sichon1» = true ∧
     (context2bp9.drop 25).take 2 = ["בחדש", "החמישי"] ∧
     (context2bp9.drop 36).take 3 = ["בעשתי", "עשר", "חדש"] ∧
     (context2bp11.drop 11).take 6 = ["שנת", "ארבעים", "שנת", "ארבעים", "לגזרה", "שוה"] ∧
     (words.drop 0).take 6 = ["ויציאת", "מצרים", "גופה", "מנלן", "דמניסן", "מנינן"]) ∧
    (yearIndex y b 5 ≠ yearIndex y b 11 ↔ 5 < b ∧ b ≤ 11) := by
  refine ⟨by decide, ?_⟩
  unfold yearIndex
  split <;> split <;> omega

theorem twoCandidates (y b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 6).take 3 = ["דילמא", "מתשרי", "מנינן"]) ∧
    ((b = 1 ∨ b = 7) → (yearIndex y b 5 = yearIndex y b 11 ↔ b = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold yearIndex
  split <;> split <;> omega

end Talmud.TheFifthMonthAndTheEleventh
