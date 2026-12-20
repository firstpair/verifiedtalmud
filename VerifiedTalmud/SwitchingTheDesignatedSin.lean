import VerifiedTalmud.Catalog
/-! 28a:3–4, 28a:5–6, 28a:7, 28a:8–9. For the example of forbidden fat and blood the animal yields neither misuse nor atonement. Equal severity by itself does not supply identity of the intended sin. Track misuse and atonement, in that order, for the two examples adduced in the attempted distinction. This records the argument before the restrictive verse. For fulfillment test both whose offering it is and whether it is for the designated sin. Do not turn the preceding suggestion about money into an unconditional permission. Compare an unblemished animal with an animal consecrated for value. The latter shares the monetary classification under the proposed answer. -/
namespace Talmud.SwitchingTheDesignatedSin
open Catalog

def paragraph3 : List String := ["יכול", "לא", "יצא", "בבהמה", "שהפריש", "לעצמו", "מן", "הקלה", "על", "הקלה", "או", "מן", "החמורה", "על", "החמורה", "אפי'", "מן", "הקלה", "על", "החמורה", "או", "מן", "החמורה", "על", "הקלה"]
def paragraph4 : List String := ["שכן", "אם", "הפריש", "בהמה", "על", "החלב", "והביא", "על", "הדם", "או", "על", "הדם", "והביא", "על", "החלב", "שהרי", "לא", "מעל", "ולא", "כיפר"]
def paragraph5 : List String := ["אבל", "יוצא", "במעות", "שהפריש", "לעצמו", "מן", "הקלה", "לקלה", "ומן", "החמורה", "לחמורה", "מן", "החמורה", "לקלה", "ומן", "הקלה", "לחמורה"]
def paragraph6 : List String := ["שכן", "אם", "הפריש", "לעצמו", "מעות", "מן", "החלב", "והביא", "על", "הדם", "על", "הדם", "והביא", "על", "החלב", "שהרי", "מעל", "וכיפר"]
def paragraph7 : List String := ["ת\"ל", "על", "חטאתו", "עד", "שיהא", "קרבנו", "לשם", "חטאו"]
def paragraph8 : List String := ["קתני", "מיהת", "בהמה", "מאי", "לאו", "אפי'", "בעלת", "מום", "לא", "תמימה"]
def paragraph9 : List String := ["אבל", "בעלת", "מום", "מאי", "כסתומה", "דמיא", "מאי", "איריא", "דקתני", "מעות", "שהפריש", "אביו", "ליתני", "בעלת", "מום", "הכי", "נמי", "דלמאי", "חזיא", "לדמי", "דמי", "היינו", "מעות:"]
def context27bp6 : List String := ["מתיב", "רבא", "(ויקרא", "ד,", "כג)", "קרבנו", "בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבן", "אביו", "יכול", "לא", "יצא", "בקרבנו", "של", "אביו", "שהפריש", "מן", "הקלה", "על", "החמורה", "או", "מן", "החמורה", "על", "הקלה"]
def context28ap1 : List String := ["בזמן", "שהן", "סתומין", "ולא", "בזמן", "שהן", "מפורשין", "ת\"ל", "(ויקרא", "ד,", "כג)", "קרבנו", "בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבן", "אביו"]
def context28ap2 : List String := ["יכול", "לא", "יצא", "במעות", "שהפריש", "אפי'", "מן", "הקלה", "על", "הקלה", "מן", "החמורה", "על", "החמורה", "אבל", "יוצא", "בקרבן", "שהפריש", "לעצמו", "מן", "הקלה", "על", "החמורה", "מן", "החמורה", "על", "הקלה", "ת\"ל", "(ויקרא", "ד,", "כג)", "קרבנו", "על", "חטאתו", "עד", "שיהא", "קרבנו", "לשום", "חטאו"]
def context27bp5 : List String := ["הכי", "נמי", "בעלת", "מום", "למאי", "קדישא", "לדמי", "דמי", "היינו", "מעות"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

def priorExample (money : Bool) := (money, money)
def qualifies (own intendedSin : Bool) := own && intendedSin
def valueOnly (cash blemish : Bool) := cash || blemish

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context27bp6.drop 0).take 2 = ["מתיב", "רבא"]) else
  false

theorem animal (own : Bool) :
    ((context28ap1.drop 12).take 7 = ["בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבן", "אביו"] ∧
     (words.drop 20).take 5 = ["או", "מן", "החמורה", "על", "הקלה"] ∧
     (words.drop 40).take 5 = ["שהרי", "לא", "מעל", "ולא", "כיפר"]) ∧
    (priorExample false = (false,false) ∧ qualifies own false = false) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

theorem coins :
    ((words.drop 45).take 5 = ["אבל", "יוצא", "במעות", "שהפריש", "לעצמו"] ∧
     (words.drop 77).take 3 = ["שהרי", "מעל", "וכיפר"]) ∧
    (priorExample true = (true,true) ∧ priorExample false ≠ priorExample true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem restriction (own same : Bool) :
    ((context28ap2.drop 34).take 5 = ["עד", "שיהא", "קרבנו", "לשום", "חטאו"] ∧
     (words.drop 83).take 5 = ["עד", "שיהא", "קרבנו", "לשם", "חטאו"]) ∧
    (qualifies own same ≠ own ↔ own = true ∧ same = false) := by
  refine ⟨by decide, ?_⟩
  cases own <;> cases same <;> decide

theorem value (blem : Bool) :
    (inPassage «rava» = true ∧
     (context27bp5.drop 6).take 4 = ["לדמי", "דמי", "היינו", "מעות"] ∧
     (words.drop 91).take 7 = ["מאי", "לאו", "אפי'", "בעלת", "מום", "לא", "תמימה"] ∧
     (words.drop 118).take 3 = ["דמי", "היינו", "מעות:"]) ∧
    (valueOnly false blem = valueOnly true false ↔ blem = true) := by
  refine ⟨by decide, ?_⟩
  cases blem <;> decide

end Talmud.SwitchingTheDesignatedSin
