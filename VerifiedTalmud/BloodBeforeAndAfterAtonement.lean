import VerifiedTalmud.Catalog
/-! 11a:16, 11a:17. Isolate Rabbi Yoḥanan’s comparison from the independent readings given by Ulla and the school of Rabbi Yishmael. Both assignments agree with themselves. Equality allows both readings until one side is fixed. Test the proposed default after completion. Removed ashes are treated as an express exception. Under the paired-text reply that exception is not extended to blood, so fixing the later value also fixes the earlier one. -/
namespace Talmud.BloodBeforeAndAfterAtonement
open Catalog

def paragraph16 : List String := ["ואימא", "מה", "לפני", "כפרה", "יש", "בו", "מעילה", "אף", "לאחר", "כפרה", "יש", "בו", "מעילה"]
def paragraph17 : List String := ["וכי", "יש", "לך", "דבר", "שנעשית", "מצותו", "ויש", "בו", "מעילה", "אמאי", "לא"]
def context11ap15 : List String := ["רבי", "יוחנן", "אמר", "אמר", "קרא", "(ויקרא", "יז,", "יא)", "כי", "הדם", "הוא", "בנפש", "יכפר", "לפני", "כפרה", "כלאחר", "כפרה", "הוא", "מה", "לאחר", "כפרה", "אין", "בו", "מעילה", "אף", "לפני", "כפרה", "אין", "בו", "מעילה"]
def context11ap14 : List String := ["מ\"ט", "דמ\"ד", "אין", "מועלין", "אמר", "עולא", "אמר", "קרא", "(ויקרא", "יז,", "יא)", "ואני", "נתתיו", "לכם", "שלכם", "הוא", "דבי", "ר'", "ישמעאל", "תנא", "לכפר", "לכפרה", "נתתיו", "ולא", "למעילה"]
def context11bp1 : List String := ["הרי", "תרומת", "הדשן", "שנעשה", "מצותו", "ויש", "בו", "מעילה"]
def context11bp2 : List String := ["משום", "דהוה", "ליה", "תרומת", "הדשן", "ואיברי", "שעיר", "המשתלח", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def context11bp4 : List String := ["משום", "דהוה", "ליה", "תרומת", "הדשן", "ובגדי", "כהונה", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def words : List String := paragraph16 ++ paragraph17

def fits (earlier laterStatus : Bool) := earlier == laterStatus
def continues (complete exceptionCase : Bool) := !complete || exceptionCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context11ap15.drop 0).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «ulla» then decide ((context11ap14.drop 4).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context11ap14.drop 16).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem orientation (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context11ap15.drop 13).take 5 = ["לפני", "כפרה", "כלאחר", "כפרה", "הוא"] ∧
     (words.drop 1).take 12 = ["מה", "לפני", "כפרה", "יש", "בו", "מעילה", "אף", "לאחר", "כפרה", "יש", "בו", "מעילה"]) ∧
    (fits a a = true ∧ (fits a b = true ↔ (a = true ∧ b = true) ∨ (a = false ∧ b = false))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem ashes (b e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context11bp1.drop 0).take 8 = ["הרי", "תרומת", "הדשן", "שנעשה", "מצותו", "ויש", "בו", "מעילה"] ∧
     (context11bp2.drop 12).take 7 = ["וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"] ∧
     (context11bp4.drop 3).take 4 = ["תרומת", "הדשן", "ובגדי", "כהונה"] ∧
     (words.drop 13).take 11 = ["וכי", "יש", "לך", "דבר", "שנעשית", "מצותו", "ויש", "בו", "מעילה", "אמאי", "לא"]) ∧
    (fits b (continues true e) = true ↔ b = e) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.BloodBeforeAndAfterAtonement
