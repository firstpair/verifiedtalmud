import VerifiedTalmud.Catalog
/-! 50a:14, 50a:18–19, 50a:20. Set the analogy with the morning daily offering alongside Abaye’s question about tending lights. In this model either using the analogy or supplying earlier lighting supports a morning start. The analogy is decisive only in the absence of earlier lighting. Rav Pappa identifies an exceptional individual offering on the outer altar. With ordinary donations otherwise excluded, changing the occasion matters for exactly one combination of donor and altar. Continue the question onto the next side. The reply excludes voluntary community incense on either altar. The leaders’ precedent changes neither outcome. -/
namespace Talmud.TheFirstIncenseAndTheOneTimeOffering
open Catalog

def paragraph14 : List String := ["ולמ\"ד", "בקטרת", "הסמים", "של", "שחר", "גמר", "ממזבח", "העולה", "מה", "להלן", "בתמיד", "של", "שחר", "אף", "כאן", "בקטרת", "הסמים", "של", "שחר:"]
def paragraph18 : List String := ["אלא", "יחיד", "על", "מזבח", "החיצון", "הוא", "דלא", "הא", "על", "מזבח", "הפנימי", "מקריב", "ותו", "על", "מזבח", "החיצון", "יחיד", "הוא", "דלא", "הא", "ציבור", "מקרבו"]
def paragraph19 : List String := ["והתניא", "יכול", "יהא", "יחיד", "מתנדב", "ומביא", "כיוצא", "בה", "נדבה", "וקורא", "אני", "בה", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "תשמר", "ועשית", "ת\"ל", "(שמות", "ל,", "ט)", "לא", "תעלו", "עליו", "קטרת", "זרה"]
def paragraph20 : List String := ["יכול", "לא", "יהא", "יחיד", "מביא", "שאין", "מביא", "חובתו", "כיוצא", "בה"]
def context50ap12 : List String := ["אמר", "אביי", "מסתברא", "כמ\"ד", "בקטרת", "הסמים", "של", "בין", "הערבים", "דכתיב", "(שמות", "ל,", "ז)", "בבקר", "בבקר", "בהיטיבו", "את", "הנרות", "יקטירנה"]
def context50ap17 : List String := ["ת\"ר", "זהו", "קטרת", "שעלתה", "ליחיד", "על", "מזבח", "החיצון", "והוראת", "שעה", "היתה", "היכא", "אמר", "רב", "פפא", "בנשיאים"]
def context50ap13 : List String := ["אי", "לאו", "דעבד", "הדלקה", "מאורתא", "הטבה", "בצפרא", "מהיכא"]
def context50bp1 : List String := ["אבל", "צבור", "יהא", "מביא", "שמביא", "חובה", "כיוצא", "בה", "ת\"ל", "(שמות", "ל,", "ט)", "לא", "תעלו"]
def context50bp2 : List String := ["יכול", "לא", "יעלו", "על", "מזבח", "הפנימי", "אבל", "יעלו", "על", "מזבח", "החיצון", "ת\"ל", "(שמות", "לא,", "יא)", "את", "שמן", "המשחה", "ואת", "קטרת", "הסמים", "לקודש", "ככל", "אשר", "צויתיך", "יעשו", "אין", "לך", "אלא", "מה", "שאמור", "בענין"]
def context50bp3 : List String := ["אמר", "רב", "פפא", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "ציבור", "על", "מזבח", "החיצון", "דלא", "אשכחן", "ולא", "מיבעיא", "יחיד", "על", "מזבח", "הפנימי", "דלא", "אשכחן", "אלא", "אפילו", "יחיד", "על", "מזבח", "החיצון", "דאשכחן", "בנשיאים", "הוראת", "שעה", "היתה:"]
def words : List String := paragraph14 ++ paragraph18 ++ paragraph19 ++ paragraph20

def morning (copyOuter lampsAlreadyLit : Bool) :=
  copyOuter || lampsAlreadyLit
def exceptionCase (individual outer inaugural : Bool) := individual && outer && inaugural

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context50ap12.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav-pappa» then decide ((context50ap17.drop 12).take 4 = ["אמר", "רב", "פפא", "בנשיאים"]) else
  false

theorem dedication (l : Bool) :
    (inPassage «abaye» = true ∧
     (context50ap13.drop 0).take 5 = ["אי", "לאו", "דעבד", "הדלקה", "מאורתא"] ∧
     (words.drop 5).take 14 = ["גמר", "ממזבח", "העולה", "מה", "להלן", "בתמיד", "של", "שחר", "אף", "כאן", "בקטרת", "הסמים", "של", "שחר:"]) ∧
    (morning true l ≠ morning false l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem donations (i o : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context50bp3.drop 30).take 3 = ["הוראת", "שעה", "היתה:"] ∧
     (words.drop 26).take 5 = ["הא", "על", "מזבח", "הפנימי", "מקריב"] ∧
     (words.drop 64).take 5 = ["לא", "תעלו", "עליו", "קטרת", "זרה"]) ∧
    (exceptionCase i o true ≠ exceptionCase i o false ↔ i = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem community (i o d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context50bp1.drop 0).take 8 = ["אבל", "צבור", "יהא", "מביא", "שמביא", "חובה", "כיוצא", "בה"] ∧
     (context50bp2.drop 26).take 6 = ["אין", "לך", "אלא", "מה", "שאמור", "בענין"] ∧
     (context50bp3.drop 30).take 3 = ["הוראת", "שעה", "היתה:"] ∧
     (words.drop 69).take 10 = ["יכול", "לא", "יהא", "יחיד", "מביא", "שאין", "מביא", "חובתו", "כיוצא", "בה"]) ∧
    (exceptionCase false o d = false ∧ exceptionCase i o false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> cases d <;> decide

end Talmud.TheFirstIncenseAndTheOneTimeOffering
