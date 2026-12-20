import VerifiedTalmud.Catalog
/-! 54a:6–7. Use the pair of reports of good or bad news. The duty to respond is present in both, while interchanging the reports interchanges the two formulas. Test entry conditions listed here, grouping staff, footwear and purse as equipment. Even a traveler without these or dusty feet must avoid using the Temple Mount as a shortcut. The separate conduct rules are outside this test. -/
namespace Talmud.BlessingAndReverence
open Catalog

def paragraph6 : List String := ["חייב", "אדם", "לברך", "על", "הרעה", "כשם", "שמברך", "על", "הטובה", "שנאמר", "(דברים", "ו,", "ה)", "ואהבת", "את", "ה'", "אלהיך", "בכל", "לבבך", "וגו'", "בכל", "לבבך", "בשני", "יצריך", "ביצר", "טוב", "וביצר", "הרע", "ובכל", "נפשך", "אפילו", "הוא", "נוטל", "את", "נפשך", "ובכל", "מאדך", "בכל", "ממונך", "ד\"א", "בכל", "מאדך", "בכל", "מדה", "ומדה", "שהוא", "מודד", "לך", "הוי", "מודה", "לו"]
def paragraph7 : List String := ["לא", "יקל", "אדם", "את", "ראשו", "כנגד", "שער", "המזרח", "שהוא", "מכוון", "כנגד", "בית", "קדשי", "הקדשים", "ולא", "יכנס", "להר", "הבית", "במקלו", "ובמנעלו", "ובפונדתו", "ובאבק", "שעל", "רגליו", "ולא", "יעשנו", "קפנדריא", "ורקיקה", "מקל", "וחומר"]
def context54ap3 : List String := ["על", "הגשמים", "ועל", "בשורות", "טובות", "אומר", "ברוך", "הטוב", "והמטיב", "על", "בשורות", "רעות", "אומר", "ברוך", "דיין", "האמת", "בנה", "בית", "חדש", "וקנה", "כלים", "חדשים", "אומר", "ברוך", "שהחיינו", "וקיימנו", "והגיענו", "לזמן", "הזה", "מברך", "על", "הרעה", "מעין", "על", "הטובה", "ועל", "הטובה", "מעין", "על", "הרעה"]
def words : List String := paragraph6 ++ paragraph7

inductive Response where
  | benefactor | judge
  deriving DecidableEq
def respond (good : Bool) : Option Response := if good then some .benefactor else some .judge
def path (gear dust shortcut : Bool) := !(gear || dust || shortcut)

theorem sameDuty (good : Bool) :
    ((context54ap3.drop 9).take 7 = ["על", "בשורות", "רעות", "אומר", "ברוך", "דיין", "האמת"] ∧
     (words.drop 0).take 9 = ["חייב", "אדם", "לברך", "על", "הרעה", "כשם", "שמברך", "על", "הטובה"]) ∧
    ((respond good).isSome = true ∧ respond good ≠ respond (!good)) := by
  refine ⟨by decide, ?_⟩
  cases good <;> decide

theorem approach (gear dust : Bool) :
    ((words.drop 75).take 3 = ["ולא", "יעשנו", "קפנדריא"]) ∧
    (path gear dust true = false ∧ (path gear dust false = true ↔ gear = false ∧ dust = false)) := by
  refine ⟨by decide, ?_⟩
  cases gear <;> cases dust <;> decide

end Talmud.BlessingAndReverence
