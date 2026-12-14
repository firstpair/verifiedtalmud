import VerifiedTalmud.Catalog
/-! 54a:6–7. The flags mark living in the husband’s house and Mar bar Rav Ashi’s view. On Rav Yosef’s reading she still has sustenance; Mar bar Rav Ashi denies it, and the halakha does not follow him. The flags mark a proposal of marriage and her agreement. With both she loses sustenance; Rav Anan adds that her reason for refusing matters. -/
namespace Talmud.WidowInHouseNotHut
open Catalog

def paragraph6 : List String := ["את", "תהא", "יתבא", "בביתי", "וכו':", "תני", "רב", "יוסף", "בביתי", "ולא", "בביקתי", "אבל", "מזוני", "אית", "לה", "מר", "בר", "רב", "אשי", "אמר", "אפילו", "מזוני", "נמי", "לית", "לה", "ולית", "הלכתא", "כמר", "בר", "רב", "אשי"]
def paragraph7 : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "תבעוה", "להנשא", "ונתפייסה", "אין", "לה", "מזונות", "הא", "לא", "נתפייסה", "יש", "לה", "מזונות", "אמר", "רב", "ענן", "לדידי", "מפרשא", "לי", "מיניה", "דמר", "שמואל", "אמרה", "מחמת", "פלוני", "בעלי", "יש", "לה", "מזונות", "מחמת", "בני", "אדם", "שאינן", "מהוגנין", "לה", "אין", "לה", "מזונות"]

def words : List String := paragraph6 ++ paragraph7
abbrev sustenance (livesInHouse marView : Bool) : Bool := !marView || livesInHouse
abbrev hasSustenance (proposed agreed : Bool) : Bool := !(proposed && agreed)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["רב", "יוסף"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 15).take 5 = ["מר", "בר", "רב", "אשי", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-anan» then decide ((words.drop 49).take 2 = ["רב", "ענן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 11).take 4 = ["אבל", "מזוני", "אית", "לה"]) ∧
    (sustenance h false = true ∧ (sustenance h true = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 36).take 6 = ["תבעוה", "להנשא", "ונתפייסה", "אין", "לה", "מזונות"]) ∧
    (hasSustenance p a = false ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.WidowInHouseNotHut
