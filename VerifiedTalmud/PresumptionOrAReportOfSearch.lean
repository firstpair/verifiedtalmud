import VerifiedTalmud.Catalog
/-! 4b:1, 4b:2–3, 4b:4–5. For the question put to Rav Naḥman bar Yitzḥak compare a general presumption of search with reliance only on a report. A presumption fills a particular evidentiary gap. A statement about who is trusted can yield the same observed acceptance even when the underlying presumption differs. Compare what happens when the report is removed. Assume an initially unsearched house is established independently. A report of a later search can change the answer whichever presumption ordinarily applies. The passage invokes the rabbinic status of the search obligation. -/
namespace Talmud.PresumptionOrAReportOfSearch
open Catalog

def paragraph1 : List String := ["לאו", "משום", "דחזקתו", "בדוק", "דקסבר", "הכל", "חברים", "הם", "אצל", "בדיקת", "חמץ", "דתניא", "חבר", "שמת", "והניח", "מגורה", "מליאה", "פירות", "אפי'", "הן", "בני", "יומן", "הרי", "הן", "בחזקת", "מתוקנים"]
def paragraph2 : List String := ["וממאי", "דילמא", "שאני", "הכא", "משום", "דקאמרי", "הני", "אטו", "אמירה", "דהני", "מידי", "מששא", "אית", "ביה"]
def paragraph3 : List String := ["אלא", "מאי", "דחזקתו", "בדוק", "האי", "הכל", "נאמנים", "כל", "הבתים", "בחזקת", "בדוקין", "בארבעה", "עשר", "מיבעי", "ליה"]
def paragraph4 : List String := ["אלא", "מאי", "משום", "אמירה", "דהני", "הא", "לא", "אמרי", "הני", "לא", "תפשוט", "מיניה", "דאין", "חזקתו", "בדוק"]
def paragraph5 : List String := ["לא", "לעולם", "אימא", "לך", "חזקתו", "בדוק", "והכא", "במאי", "עסקינן", "דמוחזק", "לן", "דלא", "בדק", "וקאמרי", "הני", "בדקיניה", "מהו", "דתימא", "לא", "להימנינהו", "רבנן", "קמ\"ל", "כיון", "דבדיקת", "חמץ", "מדרבנן", "הוא", "דמדאורייתא", "בביטול", "בעלמא", "סגי", "ליה", "הימנוהו", "רבנן", "בדרבנן:"]
def context4ap12 : List String := ["אמר", "להו", "רב", "נחמן", "בר", "יצחק", "תניתוה", "הכל", "נאמנים", "על", "ביעור", "חמץ", "אפילו", "נשים", "אפילו", "עבדים", "אפילו", "קטנים", "מאי", "טעמא", "מהימני"]
def context4ap11 : List String := ["בעו", "מיניה", "מרב", "נחמן", "בר", "יצחק", "המשכיר", "בית", "לחברו", "בארבעה", "עשר", "חזקתו", "בדוק", "או", "אין", "חזקתו", "בדוק", "למאי", "נ\"מ", "לישייליה", "דליתיה", "להאי", "דלשיוליה", "לאטרוחי", "להאי", "מאי"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5

def accept (presumption refuted reported : Bool) :=
  (presumption && !refuted) || reported

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((context4ap12.drop 2).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem granary (r t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (context4ap12.drop 7).take 5 = ["הכל", "נאמנים", "על", "ביעור", "חמץ"] ∧
     (context4ap11.drop 11).take 6 = ["חזקתו", "בדוק", "או", "אין", "חזקתו", "בדוק"] ∧
     (words.drop 5).take 6 = ["הכל", "חברים", "הם", "אצל", "בדיקת", "חמץ"] ∧
     (words.drop 22).take 4 = ["הרי", "הן", "בחזקת", "מתוקנים"]) ∧
    (accept true r t ≠ accept false r t ↔ r = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

theorem wording (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (context4ap12.drop 7).take 5 = ["הכל", "נאמנים", "על", "ביעור", "חמץ"] ∧
     (words.drop 27).take 6 = ["דילמא", "שאני", "הכא", "משום", "דקאמרי", "הני"] ∧
     (words.drop 47).take 8 = ["כל", "הבתים", "בחזקת", "בדוקין", "בארבעה", "עשר", "מיבעי", "ליה"]) ∧
    (accept true r true = accept false r true ∧ (accept true r false ≠ accept false r false ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem countercase (p : Bool) :
    ((words.drop 60).take 5 = ["הא", "לא", "אמרי", "הני", "לא"] ∧
     (words.drop 79).take 7 = ["דמוחזק", "לן", "דלא", "בדק", "וקאמרי", "הני", "בדקיניה"]) ∧
    (accept p true true ≠ accept p true false ∧ accept p true true = accept (!p) true true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PresumptionOrAReportOfSearch
