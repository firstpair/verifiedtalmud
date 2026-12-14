import VerifiedTalmud.Catalog
/-! 52b:6–8. At first he relied on the verse about not hiding from one’s own flesh; in the end he held that an important person is different. Jerusalem and Galilee wrote that she stays all the days of her widowhood; in Judea the heirs may pay her marriage contract and release her. Paragraph 7, on sons and daughters, is not modeled. -/
namespace Talmud.WidowsDwellingByLocalWording
open Catalog

def paragraph6 : List String := ["אמר", "רבי", "יוחנן", "עשינו", "עצמינו", "כעורכי", "הדיינין", "מעיקרא", "מאי", "סבר", "ולבסוף", "מאי", "סבר", "מעיקרא", "סבר", "(ישעיהו", "נח,", "ז)", "ומבשרך", "לא", "תתעלם", "ולבסוף", "סבר", "אדם", "חשוב", "שאני:"]
def paragraph7 : List String := ["מתני׳", "לא", "כתב", "לה", "בנין", "דכרין", "דיהוו", "ליכי", "מינאי", "אינון", "ירתון", "כסף", "כתובתיך", "יתר", "על", "חולקהון", "דעם", "אחוהון", "חייב", "שהוא", "תנאי", "ב\"ד", "בנן", "נוקבן", "דיהוין", "ליכי", "מינאי", "יהוין", "יתבן", "בביתי", "ומיתזנן", "מנכסי", "עד", "דתלקחון", "לגוברין", "חייב", "שהוא", "תנאי", "בית", "דין"]
def paragraph8 : List String := ["את", "תהא", "יתבא", "בביתי", "ומיתזנא", "מנכסי", "כל", "ימי", "מיגר", "אלמנותיך", "בביתי", "חייב", "שהוא", "תנאי", "בית", "דין", "כך", "היו", "אנשי", "ירושלים", "כותבין", "אנשי", "גליל", "היו", "כותבין", "כאנשי", "ירושלים", "אנשי", "יהודה", "היו", "כותבין", "עד", "שירצו", "היורשין", "ליתן", "לך", "כתובתיך", "לפיכך", "אם", "רצו", "יורשין", "נותנין", "לה", "כתובתה", "ופוטרין", "אותה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayAdvise (relative importantPerson : Bool) := relative && !importantPerson
abbrev heirsMayDismiss (judeanWording ketubahPaid : Bool) := judeanWording && ketubahPaid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "יוחנן", "עשינו"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["עשינו", "עצמינו", "כעורכי", "הדיינין"] ∧
     (words.drop 21).take 5 = ["ולבסוף", "סבר", "אדם", "חשוב", "שאני:"]) ∧
    (mayAdvise true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (j p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 93).take 10 = ["אנשי", "יהודה", "היו", "כותבין", "עד", "שירצו", "היורשין", "ליתן", "לך", "כתובתיך"] ∧
     (words.drop 107).take 5 = ["נותנין", "לה", "כתובתה", "ופוטרין", "אותה:"]) ∧
    (heirsMayDismiss j p = true ↔ j = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases p <;> decide

end Talmud.WidowsDwellingByLocalWording
