import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 113b:2–4. Read literally, the teaching recited by Rabba bar Ḥanina would let sons inherit only from one who died by day. The flag records daytime. The teaching is taken to concern the court procedure of inheritance, which like other judgment belongs to the day. -/
namespace Talmud.InheritanceByDay
open Catalog

def paragraph2 : List String := ["תני", "רב", "שמואל", "בר", "רב", "יצחק", "קמיה", "דרב", "הונא", "וירש", "מקיש", "ירושה", "שניה", "לירושה", "ראשונה", "מה", "ירושה", "ראשונה", "בן", "קודם", "לבת", "אף", "ירושה", "שניה", "בן", "קודם", "לבת"]
def paragraph3 : List String := ["תני", "רבה", "בר", "חנינא", "קמיה", "דרב", "נחמן", "(דברים", "כא,", "טז)", "והיה", "ביום", "הנחילו", "את", "בניו", "ביום", "אתה", "מפיל", "נחלות", "ואי", "אתה", "מפיל", "נחלות", "בלילה", "א\"ל", "אביי", "אלא", "מעתה", "דשכיב", "ביממא", "הוא", "דירתי", "ליה", "בניה", "מאן", "דשכיב", "בליליא", "לא", "ירתי", "ליה", "בניה"]
def paragraph4 : List String := ["דלמא", "דין", "נחלות", "קא", "אמרת", "דתניא", "(במדבר", "כז,", "יא)", "והיתה", "לבני", "ישראל", "לחוקת", "משפט", "אורעה", "כל", "הפרשה", "כולה", "להיות", "דין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev literalInherits (diedByDay : Bool) := diedByDay
abbrev courtSits (day : Bool) := day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 2).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 1 = ["הונא"]) else
  if p = «rabbah-b-hanina» then decide ((words.drop 28).take 3 = ["רבה", "בר", "חנינא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 33).take 1 = ["נחמן"]) else
  if p = «abaye» then decide ((words.drop 52).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-hanina» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 9 = ["ביום", "אתה", "מפיל", "נחלות", "ואי", "אתה", "מפיל", "נחלות", "בלילה"] ∧
     (words.drop 61).take 7 = ["מאן", "דשכיב", "בליליא", "לא", "ירתי", "ליה", "בניה"]) ∧
    (literalInherits d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-hanina» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 68).take 5 = ["דלמא", "דין", "נחלות", "קא", "אמרת"] ∧
     (words.drop 15).take 12 = ["מה", "ירושה", "ראשונה", "בן", "קודם", "לבת", "אף", "ירושה", "שניה", "בן", "קודם", "לבת"]) ∧
    (courtSits d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.InheritanceByDay
