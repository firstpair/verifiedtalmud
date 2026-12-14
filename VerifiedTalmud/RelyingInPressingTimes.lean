import VerifiedTalmud.Catalog
/-! 45a:2. The lamp is set aside; the second flag marks a pressing hour. The text has Rav Kahana and Rav Ashi put the question to Rav; they are not linked. -/
namespace Talmud.RelyingInPressingTimes
open Catalog

def words : List String := ["ורב", "כרבי", "יהודה", "ס\"ל", "והא", "בעו", "מיניה", "דרב", "מהו", "לטלטולי", "שרגא", "דחנוכתא", "מקמי", "חברי", "בשבתא", "ואמר", "להו", "שפיר", "דמי", "שעת", "הדחק", "שאני", "דהא", "א\"ל", "רב", "כהנא", "ורב", "אשי", "לרב", "הכי", "הלכתא", "אמר", "להו", "כדי", "הוא", "ר'", "שמעון", "לסמוך", "עליו", "בשעת", "הדחק"]

abbrev mayMove (setAside pressing : Bool) := !setAside || pressing
def authority (pressing : Bool) : Person := if pressing then «shimon-bar-yochai» else «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 28).take 2 = ["לרב", "הכי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["כרבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 2 = ["שמעון", "לסמוך"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 3 = ["שעת", "הדחק", "שאני"]) ∧
    (mayMove true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 4 = ["לסמוך", "עליו", "בשעת", "הדחק"]) ∧
    (authority true = «shimon-bar-yochai» ∧ authority false = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelyingInPressingTimes
