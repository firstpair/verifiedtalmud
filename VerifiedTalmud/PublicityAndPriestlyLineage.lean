import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24b:10–12. Use severity for the private teruma case and publicity for the blessing. For either answer on teruma, models disagree on the blessing. The following dispute between Rav Ḥisda and Rabbi Avina does not assign them sides by name. Rabbi Yosei’s example names Habaiah, Hakkoz and the family called after Barzillai the Gileadite. The Tirshatha restricts their access after a failed register search. A weakened presumption can block an inference from continued practice even if such practice normally suffices. -/
namespace Talmud.PublicityAndPriestlyLineage
open Catalog

def paragraph10 : List String := ["איבעיא", "להו", "מהו", "להעלות", "מנשיאות", "כפים", "ליוחסין", "תיבעי", "למ\"ד", "מעלין", "מתרומה", "ליוחסין", "ותיבעי", "למ\"ד", "אין", "מעלין"]
def paragraph11 : List String := ["תיבעי", "למ\"ד", "מעלין", "הני", "מילי", "תרומה", "דעון", "מיתה", "היא", "אבל", "נשיאות", "כפים", "דאיסור", "עשה", "לא", "או", "דלמא", "לא", "שנא"]
def paragraph12 : List String := ["תיבעי", "למ\"ד", "אין", "מעלין", "הני", "מילי", "תרומה", "דמיתאכלא", "בצנעא", "אבל", "נשיאות", "כפים", "דבפרהסיא", "אי", "לאו", "כהן", "הוא", "כולי", "האי", "לא", "מחציף", "אינש", "נפשיה", "או", "דלמא", "לא", "שנא"]
def context24bp13 : List String := ["רב", "חסדא", "ורבי", "אבינא", "חד", "אמר", "מעלין", "וחד", "אמר", "אין", "מעלין", "א\"ל", "רב", "נחמן", "בר", "יצחק", "לרבא", "מהו", "להעלות", "מנשיאות", "כפים", "ליוחסין", "א\"ל", "פלוגתא", "דרב", "חסדא", "ורבי", "אבינא"]
def context24bp14 : List String := ["הלכתא", "מאי", "א\"ל", "אנא", "מתניתא", "ידענא", "דתניא", "ר'", "יוסי", "אומר", "גדולה", "חזקה", "שנאמר", "(עזרא", "ב,", "סא)", "ומבני", "הכהנים", "בני", "חביה", "בני", "הקוץ", "בני", "ברזילי", "אשר", "לקח", "מבנות", "ברזילי", "הגלעדי", "אשה", "ויקרא", "על", "שמם", "אלה", "בקשו", "כתבם", "המתיחשים", "ולא", "נמצאו", "ויגאלו", "מן", "הכהונה", "ויאמר", "התרשתא", "להם", "אשר", "לא", "יאכלו", "מקדש", "הקדשים", "עד", "עמוד", "כהן", "לאורים", "ותומים"]
def context24bp15 : List String := ["אמר", "להם", "הרי", "אתם", "בחזקתכם", "במה", "הייתם", "אוכלים", "בגולה", "בקדשי", "הגבול", "אף", "כאן", "בקדשי", "הגבול", "ואי", "סלקא", "דעתך", "מעלין", "מנשיאות", "כפים", "ליוחסין", "הני", "כיון", "דפרסי", "ידייהו", "אתי", "לאסוקינהו"]
def context24bp16 : List String := ["שאני", "הכא", "דריע", "חזקייהו", "דאי", "לא", "תימא", "הכי", "למאן", "דאמר", "מעלין", "מתרומה", "ליוחסין", "כיון", "דאכלי", "בתרומה", "אתי", "לאסוקינהו", "אלא", "לאו", "משום", "דריע", "חזקייהו"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12

def credit (usesSeverity usesPublicity risk publicAct : Bool) :=
  (usesSeverity && risk) || (usesPublicity && publicAct)
def inferLineage (accept weakened practice : Bool) := accept && !weakened && practice

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context24bp13.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-avina» then decide ((context24bp13.drop 2).take 2 = ["ורבי", "אבינא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context24bp14.drop 8).take 4 = ["יוסי", "אומר", "גדולה", "חזקה"]) else
  if p = «habaiah-priestly-family» then decide ((context24bp14.drop 18).take 2 = ["בני", "חביה"]) else
  if p = «hakkoz-priestly-family» then decide ((context24bp14.drop 20).take 2 = ["בני", "הקוץ"]) else
  if p = «barzillai-priestly-family» then decide ((context24bp14.drop 22).take 2 = ["בני", "ברזילי"]) else
  if p = «barzilai-the-giladi» then decide ((context24bp14.drop 26).take 3 = ["מבנות", "ברזילי", "הגלעדי"]) else
  if p = «tirshatha-ezra» then decide ((context24bp14.drop 42).take 2 = ["ויאמר", "התרשתא"]) else
  false

theorem independent (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 2).take 5 = ["מהו", "להעלות", "מנשיאות", "כפים", "ליוחסין"] ∧
     (words.drop 19).take 6 = ["הני", "מילי", "תרומה", "דעון", "מיתה", "היא"] ∧
     (words.drop 44).take 4 = ["אבל", "נשיאות", "כפים", "דבפרהסיא"]) ∧
    (credit s false true false = credit s true true false ∧ credit s false false true ≠ credit s true false true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem register (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «habaiah-priestly-family» = true ∧
     inPassage «hakkoz-priestly-family» = true ∧
     inPassage «barzillai-priestly-family» = true ∧
     inPassage «barzilai-the-giladi» = true ∧
     inPassage «tirshatha-ezra» = true ∧
     (context24bp14.drop 33).take 6 = ["אלה", "בקשו", "כתבם", "המתיחשים", "ולא", "נמצאו"] ∧
     (context24bp15.drop 2).take 3 = ["הרי", "אתם", "בחזקתכם"] ∧
     (context24bp16.drop 0).take 4 = ["שאני", "הכא", "דריע", "חזקייהו"] ∧
     (words.drop 7).take 3 = ["תיבעי", "למ\"ד", "מעלין"] ∧
     (words.drop 35).take 4 = ["תיבעי", "למ\"ד", "אין", "מעלין"]) ∧
    (inferLineage a true true = inferLineage false false true ∧ (inferLineage a false true ≠ inferLineage a true true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PublicityAndPriestlyLineage
