import VerifiedTalmud.Catalog
/-! 22b:4–11. Two consecutive objections about disqualification and communal service. -/
namespace Talmud.IndependentBarriersAndPaschalDeferral
open Catalog

def paragraph4 : List String := ["ומנלן", "דמחלי", "עבודה", "דכתיב", "(יחזקאל", "מד,", "ז)", "בהביאכם", "(את)", "בני", "נכר", "ערלי", "לב", "וערלי", "בשר", "להיות", "במקדשי", "לחלל", "את", "ביתי:"]
def paragraph5 : List String := ["תנו", "רבנן", "בן", "נכר", "יכול", "בן", "נכר", "ממש", "תלמוד", "לומר", "ערל", "לב", "אם", "כן", "מה", "תלמוד", "לומר", "בן", "נכר", "שנתנכרו", "מעשיו", "לאביו", "שבשמים", "ואין", "לי", "אלא", "ערל", "לב", "ערל", "בשר", "מנין", "תלמוד", "לומר", "וערל", "בשר"]
def paragraph6 : List String := ["וצריכי", "דאי", "כתב", "רחמנא", "ערל", "בשר", "משום", "דמאיס", "אבל", "ערל", "לב", "דלא", "מאיס", "אימא", "לא", "ואי", "אשמעינן", "ערל", "לב", "משום", "דאין", "לבו", "לשמים", "אבל", "ערל", "בשר", "דלבו", "לשמים", "אימא", "לא", "צריכי:"]
def paragraph7 : List String := ["טמא", "פסול:", "אמרו", "זקני", "דרום", "לא", "שנו", "אלא", "טמא", "שרץ", "אבל", "טמא", "מת", "מתוך", "שמרצה", "בציבור", "מרצה", "נמי", "ביחיד"]
def paragraph8 : List String := ["אי", "הכי", "טמא", "שרץ", "נמי", "ליתי", "בקל", "וחומר", "מטמא", "מת", "מה", "טמא", "מת", "שטעון", "הזאה", "שלישי", "ושביעי", "מרצה", "טמא", "שרץ", "שאינו", "טעון", "הזאה", "ג'", "ושביעי", "אינו", "דין", "שמרצה"]
def paragraph9 : List String := ["קסברי", "זקני", "דרום", "מכפרין", "כמתכפרין", "מה", "מתכפרין", "טמא", "מת", "אין", "טמא", "שרץ", "לא", "אף", "מכפרין", "טמא", "מת", "אין", "טמא", "שרץ", "לא"]
def paragraph10 : List String := ["מאי", "קסברי", "אי", "קסברי", "אין", "שוחטין", "וזורקין", "על", "טמא", "שרץ", "אמאי", "לא", "עבדי", "ציבור", "בטומאה", "הא", "כל", "שביחיד", "נדחה", "ציבור", "עבדי", "בטומאה"]
def paragraph11 : List String := ["אלא", "קסברי", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def excluded (heart flesh : Bool) := heart || flesh
 

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 4).take 3 = ["(יחזקאל", "מד,", "ז)"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 11).take 4 = ["ערלי", "לב", "וערלי", "בשר"] ∧
     (words.drop 17).take 3 = ["לחלל", "את", "ביתי:"] ∧
     (words.drop 39).take 4 = ["שנתנכרו", "מעשיו", "לאביו", "שבשמים"] ∧
     (words.drop 63).take 5 = ["אבל", "ערל", "לב", "דלא", "מאיס"] ∧
     (words.drop 78).take 5 = ["אבל", "ערל", "בשר", "דלבו", "לשמים"]) ∧
    ((excluded h f ≠ h ↔ f = true ∧ h = false) ∧ (excluded h f ≠ f ↔ h = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (defer communal priest : Prop) :
    ((words.drop 88).take 3 = ["אמרו", "זקני", "דרום"] ∧
     (words.drop 96).take 9 = ["אבל", "טמא", "מת", "מתוך", "שמרצה", "בציבור", "מרצה", "נמי", "ביחיד"] ∧
     (words.drop 123).take 5 = ["טמא", "שרץ", "שאינו", "טעון", "הזאה"] ∧
     (words.drop 136).take 2 = ["מכפרין", "כמתכפרין"] ∧
     (words.drop 170).take 6 = ["כל", "שביחיד", "נדחה", "ציבור", "עבדי", "בטומאה"] ∧
     (words.drop 176).take 7 = ["אלא", "קסברי", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]) ∧
    ((defer → communal) → (communal → priest) → ¬ priest → ¬ defer) := by
  refine ⟨by decide, ?_⟩
  intro h k no hp
  exact no (k (h hp))

end Talmud.IndependentBarriersAndPaschalDeferral
