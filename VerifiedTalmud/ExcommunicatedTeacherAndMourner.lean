import VerifiedTalmud.Catalog
/-! 15a:14–16. The first flag marks one under a ban (ḥerem), the second a mourner. Ezekiel was told “be silent”, so a mourner may not study Torah. The excommunicated teaches and is taught; one under ḥerem neither teaches nor is taught, though he studies alone. -/
namespace Talmud.ExcommunicatedTeacherAndMourner
open Catalog

def paragraph14 : List String := ["אבל", "אסור", "בדברי", "תורה", "מדקאמר", "רחמנא", "ליחזקאל", "דום"]
def paragraph15 : List String := ["מנודה", "מהו", "בדברי", "תורה", "אמר", "רב", "יוסף", "ת\"ש", "מנודה", "שונה", "ושונין", "לו", "נשכר", "ונשכרין", "לו"]
def paragraph16 : List String := ["מוחרם", "לא", "שונה", "ולא", "שונין", "לו", "לא", "נשכר", "ולא", "נשכרין", "לו", "אבל", "שונה", "הוא", "לעצמו", "שלא", "יפסיק", "את", "למודו", "ועושה", "לו", "חנות", "קטנה", "בשביל", "פרנסתו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mayTeach (underBan mourner : Bool) := !underBan && !mourner

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «ezekiel» then decide ((words.drop 6).take 1 = ["ליחזקאל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 4 = ["אבל", "אסור", "בדברי", "תורה"]) ∧
    (mayTeach u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 16).take 4 = ["מנודה", "שונה", "ושונין", "לו"]) ∧
    (mayTeach true m = false ∧ mayTeach false false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ExcommunicatedTeacherAndMourner
