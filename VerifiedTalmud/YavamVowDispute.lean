import VerifiedTalmud.Catalog
/-! 112a:14. Only scope of the vow is modeled. The contrasting case is a vow expressly excluding benefit from the yavam. -/
namespace Talmud.YavamVowDispute
open Catalog

def words : List String := ["רב", "אמר", "יבם", "אינו", "כבעל", "ושמואל", "אמר", "יבם", "הרי", "הוא", "כבעל", "אמר", "אביי", "כוותיה", "דרב", "מסתברא", "דתנן", "הנודרת", "הנאה", "מיבמה", "בחיי", "בעלה", "כופין", "אותו", "שיחלוץ", "ואם", "איתא", "דמסקה", "אדעתה"]

def named (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["ושמואל"]) else
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false
def included (likeHusband explicitVow : Bool) := explicitVow || likeHusband

theorem separation (e : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    named «abaye» = true ∧
    (words.drop 2).take 3 = ["יבם", "אינו", "כבעל"] ∧
    (words.drop 7).take 4 = ["יבם", "הרי", "הוא", "כבעל"] ∧
    (included false e ≠ included true e ↔ e = false) := by
  cases e <;> decide

theorem evidence (a : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    named «abaye» = true ∧
    (words.drop 13).take 3 = ["כוותיה", "דרב", "מסתברא"] ∧
    (words.drop 17).take 5 = ["הנודרת", "הנאה", "מיבמה", "בחיי", "בעלה"] ∧
    (included a true = true) := by
  cases a <;> decide

end Talmud.YavamVowDispute
