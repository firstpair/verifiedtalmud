import VerifiedTalmud.Catalog
/-! 12b:7–9. List the five shared restrictions first and the effect on the exile’s return last. Taking just the first five removes the disagreement. The interpretation at the end of this passage supplies three restrictions. Removing those and excluding the disputed consequence leaves the two marital restrictions under both views. -/
namespace Talmud.YehudaAndTheFiveSharedDuties
open Catalog

def paragraph7 : List String := ["וכולן", "נוהגין", "במרובה", "בגדים", "חוץ", "מפר", "המביא", "על", "כל", "המצות", "וכולן", "נוהגין", "במשיח", "שעבר", "חוץ", "מפר", "יוה\"כ", "ועשירית", "האיפה", "וכולן", "אין", "נוהגין", "במשוח", "מלחמה", "חוץ", "מה'", "דברים", "האמורים", "בפרשה", "לא", "פורע", "ולא", "פורם", "ואין", "מטמא", "לקרובים", "ומוזהר", "על", "הבתולה", "ואסור", "באלמנה", "ומחזיר", "את", "הרוצח", "דברי", "רבי", "יהודה", "וחכמים", "אומרים", "אינו", "מחזיר"]
def paragraph8 : List String := ["והאי", "ממאי", "דר\"ש", "היא", "א\"ר", "פפא", "מאן", "שמעת", "ליה", "דאמר", "פטור", "על", "טומאת", "מקדש", "וקדשיו", "ר\"ש:"]
def paragraph9 : List String := ["חוץ", "מה'", "דברים", "האמורים", "בפרשה:", "מה\"מ", "דת\"ר", "(ויקרא", "כא,", "י)", "והכהן", "הגדול", "מאחיו", "זה", "כהן", "גדול", "אשר", "יוצק", "על", "ראשו", "שמן", "המשחה", "זה", "משוח", "מלחמה", "ומלא", "את", "ידו", "ללבוש", "את", "הבגדים", "זה", "מרובה", "בגדים", "על", "כולן", "הוא", "אומר", "ראשו", "לא", "יפרע", "ובגדיו", "לא", "יפרום", "ועל", "כל", "נפשות", "מת", "לא", "יבא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def shared (returns : Bool) := [true,true,true,true,true,returns]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 45).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 53).take 1 = ["דר\"ש"]) else
  if p = «rav-pappa» then decide ((words.drop 56).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 29).take 4 = ["לא", "פורע", "ולא", "פורם"] ∧
     (words.drop 33).take 3 = ["ואין", "מטמא", "לקרובים"] ∧
     (words.drop 36).take 5 = ["ומוזהר", "על", "הבתולה", "ואסור", "באלמנה"] ∧
     (words.drop 47).take 4 = ["וחכמים", "אומרים", "אינו", "מחזיר"]) ∧
    (shared true ≠ shared false ∧ (shared true).take 5 = (shared false).take 5 ∧ ((shared false).filter id).length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 105).take 6 = ["ראשו", "לא", "יפרע", "ובגדיו", "לא", "יפרום"] ∧
     (words.drop 111).take 6 = ["ועל", "כל", "נפשות", "מת", "לא", "יבא"]) ∧
    (((shared b).take 5).drop 3 = [true,true]) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YehudaAndTheFiveSharedDuties
