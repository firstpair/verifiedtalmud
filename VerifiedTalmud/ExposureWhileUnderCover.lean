import VerifiedTalmud.Catalog
/-! 17b:1–2, 17b:6, 17b:10. In Rava’s revised case assume exposure through another person’s act, a warning, and all other conditions. Compare immediate liability with requiring the Temple interval outside as well. Preserve the unresolved question. In Rav Ashi’s question compare recording only counting with recording both counting and shaving consequences. Two cases can agree on counting but differ in the enlarged record. Use the distinction in the reply and its subsequent discussion. A statement about the hair at completion leaves room for either value of the impurity requirement. -/
namespace Talmud.ExposureWhileUnderCover
open Catalog

def paragraph1 : List String := ["אלא", "כגון", "שנכנס", "בשידה", "תיבה", "ומגדל", "ובא", "חבירו", "ופרע", "מעליו", "מעזיבה"]
def paragraph2 : List String := ["כי", "גמירין", "שהייה", "בבית", "המקדש", "אבל", "אבראי", "לא", "או", "דלמא", "לא", "שנא", "תיקו"]
def paragraph6 : List String := ["אבל", "תגלחת", "מאי", "זה", "מגלח", "וזה", "אינו", "מגלח", "ליתנייה", "תנא", "שביעי", "שלו", "וכל", "מילי"]
def paragraph10 : List String := ["מאי", "לאו", "תגלחת", "טומאה", "לא", "תגלחת", "טהרה", "הכי", "נמי", "מסתברא"]
def context17ap9 : List String := ["בעי", "רבא", "נזיר", "והוא", "בבית", "הקברות", "מהו", "בעי", "שהייה", "למלקות", "או", "לא"]
def context17ap10 : List String := ["היכי", "דמי", "אילימא", "דאמרי", "ליה", "לא", "תינזור", "למה", "לי", "שהייה", "נזיר", "מאי", "טעמא", "לא", "בעי", "שהייה", "דקא", "מתרי", "ביה", "ה\"נ", "קא", "מתרי", "ביה"]
def context17bp3 : List String := ["בעי", "רב", "אשי", "נזר", "והוא", "בבית", "הקברות", "טעון", "גילוח", "או", "לא", "כי", "בעי", "תגלחת", "טהור", "שנטמא", "דקא", "מטמא", "לנזירותיה", "אבל", "טמא", "שנזר", "לא", "או", "דלמא", "לא", "שנא"]
def context17bp5 : List String := ["ת\"ש", "אין", "בין", "טמא", "שנזר", "לנזיר", "טהור", "שנטמא", "אלא", "טמא", "שנזר", "שביעי", "שלו", "עולה", "לו", "מן", "המנין", "ונזיר", "טהור", "שנטמא", "אין", "שביעי", "שלו", "עולה", "לו", "מן", "המנין", "מאי", "לאו", "הא", "לתגלחת", "זה", "וזה", "שוין", "לא", "הא", "למלקות", "זה", "וזה", "שוין"]
def context17bp9 : List String := ["אמרת", "ומה", "נזיר", "בקבר", "ששערו", "ראוי", "לתגלחת", "אין", "עולין", "לו", "מן", "המנין", "ימי", "חלוטו", "שאין", "ראוי", "לתגלחת", "לא", "כ\"ש", "שאין", "עולין", "לו", "מן", "המנין"]
def context18ap1 : List String := ["דאי", "ס\"ד", "תגלחת", "טומאה", "ימי", "חלוטו", "מי", "לא", "בעי", "תגלחת", "לא", "תגלחת", "דנזירות", "קתני"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph10

def waits (delayRule : Bool) (elapsed required : Nat) :=
  !delayRule || decide (required ≤ elapsed)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context17ap9.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «rav-ashi» then decide ((context17bp3.drop 0).take 3 = ["בעי", "רב", "אשי"]) else
  false

theorem roof (e n : Nat) :
    (inPassage «rava» = true ∧
     (context17ap10.drop 16).take 3 = ["דקא", "מתרי", "ביה"] ∧
     (words.drop 2).take 4 = ["שנכנס", "בשידה", "תיבה", "ומגדל"] ∧
     (words.drop 16).take 8 = ["אבל", "אבראי", "לא", "או", "דלמא", "לא", "שנא", "תיקו"]) ∧
    (waits true e n ≠ waits false e n ↔ e < n) := by
  refine ⟨by decide, ?_⟩
  simp [waits] <;> omega

theorem seventh (a b c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context17bp5.drop 11).take 6 = ["שביעי", "שלו", "עולה", "לו", "מן", "המנין"] ∧
     (words.drop 33).take 5 = ["תנא", "שביעי", "שלו", "וכל", "מילי"]) ∧
    ((c,a) ≠ (c,b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem twoShavings (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context17bp9.drop 4).take 3 = ["ששערו", "ראוי", "לתגלחת"] ∧
     (context18ap1.drop 10).take 4 = ["לא", "תגלחת", "דנזירות", "קתני"] ∧
     (words.drop 38).take 7 = ["מאי", "לאו", "תגלחת", "טומאה", "לא", "תגלחת", "טהרה"]) ∧
    ((true,d) ≠ (true,!d) ∧ (true,d).1 = (true,!d).1) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ExposureWhileUnderCover
