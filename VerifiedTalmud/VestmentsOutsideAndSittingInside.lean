import VerifiedTalmud.Catalog
/-! 69a:14, 69a:16. Model the restriction on wearing vestments outside. The answers appeal either to clothing merely suitable for the role or to an exceptional occasion. The inner-court rule allows only kings of the house of David to sit. The answer uses Rav Ḥisda’s distinction of the women’s courtyard. -/
namespace Talmud.VestmentsOutsideAndSittingInside
open Catalog

def paragraph14 : List String := ["אי", "בעית", "אימא", "ראויין", "לבגדי", "כהונה", "ואי", "בעית", "אימא", "(תהלים", "קיט,", "קכו)", "עת", "לעשות", "לה'", "הפרו", "תורתך"]
def paragraph16 : List String := ["וכהן", "גדול", "עומד", "מכלל", "שהוא", "יושב", "והא", "אנן", "תנן"]
def context69ap10 : List String := ["יום", "שבקשו", "כותיים", "את", "בית", "אלהינו", "מאלכסנדרוס", "מוקדון", "להחריבו", "ונתנו", "להם", "באו", "והודיעו", "את", "שמעון", "הצדיק", "מה", "עשה", "לבש", "בגדי", "כהונה", "ונתעטף", "בבגדי", "כהונה", "ומיקירי", "ישראל", "עמו", "ואבוקות", "של", "אור", "בידיהן", "וכל", "הלילה", "הללו", "הולכים", "מצד", "זה", "והללו", "הולכים", "מצד", "זה", "עד", "שעלה", "עמוד", "השחר"]
def context69bp1 : List String := ["אין", "ישיבה", "בעזרה", "אלא", "למלכי", "בית", "דוד", "בלבד", "שנאמר", "(דברי", "הימים", "א", "יז,", "טז)", "ויבא", "המלך", "דוד", "וישב", "לפני", "ה'", "כדאמר", "רב", "חסדא", "בעזרת", "נשים", "הכא", "נמי", "בעזרת", "נשים"]
def words : List String := paragraph14 ++ paragraph16

def violation (actual emergency : Bool) := actual && !emergency
def maySit (inner davidic : Bool) := !inner || davidic

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((context69ap10.drop 14).take 2 = ["שמעון", "הצדיק"]) else
  if p = «alexander» then decide ((context69ap10.drop 6).take 2 = ["מאלכסנדרוס", "מוקדון"]) else
  if p = «rav-chisda» then decide ((context69bp1.drop 21).take 2 = ["רב", "חסדא"]) else
  if p = «king-david» then decide ((context69bp1.drop 15).take 2 = ["המלך", "דוד"]) else
  false

theorem twoAnswers (a e : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     inPassage «alexander» = true ∧
     (words.drop 3).take 3 = ["ראויין", "לבגדי", "כהונה"] ∧
     (words.drop 12).take 2 = ["עת", "לעשות"]) ∧
    (violation a e = false ↔ a = false ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

theorem placeOfTheReading (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «king-david» = true ∧
     (context69bp1.drop 25).take 4 = ["הכא", "נמי", "בעזרת", "נשים"] ∧
     (words.drop 17).take 6 = ["וכהן", "גדול", "עומד", "מכלל", "שהוא", "יושב"]) ∧
    (maySit false d ≠ maySit true d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.VestmentsOutsideAndSittingInside
