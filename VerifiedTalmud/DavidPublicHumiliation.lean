import VerifiedTalmud.Catalog
/-! 59a:1–2. Compare only the two cases as contrasted by Rava, taking the first case as the baseline with a share. In a model where public humiliation removes an otherwise retained share, the change is observable exactly when the baseline retained it. -/
namespace Talmud.DavidPublicHumiliation
open Catalog

def paragraph1 : List String := ["נוח", "לו", "לאדם", "שיבא", "על", "ספק", "אשת", "איש", "ואל", "ילבין", "פני", "חבירו", "ברבים", "מנ\"ל", "מדדרש", "רבא", "דדרש", "רבא", "מאי", "דכתיב", "(תהלים", "לה,", "טו)", "ובצלעי", "שמחו", "ונאספו", "קרעו", "ולא", "דמו", "אמר", "דוד", "לפני", "הקב\"ה", "רבש\"ע", "גלוי", "וידוע", "לפניך", "שאם", "היו", "מקרעים", "בשרי", "לא", "היה", "דמי", "שותת", "לארץ"]
def paragraph2 : List String := ["ולא", "עוד", "אלא", "אפילו", "בשעה", "שעוסקין", "בנגעים", "ואהלות", "אומרים", "לי", "דוד", "הבא", "על", "אשת", "איש", "מיתתו", "במה", "ואני", "אומר", "להם", "מיתתו", "בחנק", "ויש", "לו", "חלק", "לעוה\"ב", "אבל", "המלבין", "את", "פני", "חבירו", "ברבים", "אין", "לו", "חלק", "לעוה\"ב"]

def words : List String := paragraph1 ++ paragraph2
abbrev retainsShare (first publicShaming : Bool) := first && !publicShaming

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  if p = «king-david» then decide ((words.drop 30).take 1 = ["דוד"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 16).take 2 = ["דדרש", "רבא"] ∧
     (words.drop 29).take 2 = ["אמר", "דוד"] ∧
     (words.drop 68).take 4 = ["ויש", "לו", "חלק", "לעוה\"ב"]) ∧
    (retainsShare true false = true ∧ retainsShare b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 72).take 10 = ["אבל", "המלבין", "את", "פני", "חבירו", "ברבים", "אין", "לו", "חלק", "לעוה\"ב"]) ∧
    (retainsShare b false ≠ retainsShare b true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DavidPublicHumiliation
