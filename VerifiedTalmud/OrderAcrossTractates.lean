import VerifiedTalmud.Catalog
/-! 7a:5–6. The first flag says both mishnayot are in one tractate. The second says all of Nezikin counts as a single tractate, which Rav Huna does not accept here. Rav Yosef holds that all of Nezikin is one tractate, so the two mishnayot are ordered. -/
namespace Talmud.OrderAcrossTractates
open Catalog

def paragraph5 : List String := ["ורב", "הונא", "משום", "דאין", "סדר", "למשנה", "דאיכא", "למימר", "סתם", "תנא", "ברישא", "ואחר", "כך", "מחלוקת", "אי", "הכי", "כל", "מחלוקת", "ואחר", "כך", "סתם", "לימא", "אין", "סדר", "למשנה"]
def paragraph6 : List String := ["ורב", "הונא", "כי", "לא", "אמרינן", "אין", "סדר", "בחדא", "מסכת'", "בתרי", "מסכתי", "אמרינן", "ורב", "יוסף", "כולה", "נזיקין", "חדא", "מסכת'", "היא"]

def words : List String := paragraph5 ++ paragraph6
abbrev orderKnown (sameTractate nezikinIsOne : Bool) := sameTractate || nezikinIsOne

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["ורב", "הונא", "משום"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 37).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 3 = ["דאין", "סדר", "למשנה"]) ∧
    (orderKnown s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 37).take 5 = ["ורב", "יוסף", "כולה", "נזיקין", "חדא"]) ∧
    (orderKnown false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.OrderAcrossTractates
