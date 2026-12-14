import VerifiedTalmud.Catalog
/-! 84a:5–6. She may not marry the man named in the condition at the outset, lest people say wives are given as gifts, but if she married him she need not leave. The flags mark the named man and the initial stage. On Rav Naḥman’s reading she could marry another man, yet the condition must be fulfilled by marrying the named man; marrying another does not fulfil it. -/
namespace Talmud.NamedHusbandAfterTheCondition
open Catalog

def paragraph5 : List String := ["אלא", "אמר", "רב", "נחמן", "הכי", "קאמר", "הרי", "זו", "לא", "תנשא", "לו", "שמא", "יאמרו", "נשיהם", "נותנין", "במתנה", "ואם", "נשאת", "לו", "לא", "תצא", "דמשום", "גזרה", "לא", "מפקינן"]
def paragraph6 : List String := ["א\"ל", "רבא", "לו", "הוא", "דלא", "תנשא", "הא", "לאחר", "תנשא", "והא", "בעי", "קיומי", "לתנאה"]

def words : List String := paragraph5 ++ paragraph6
abbrev permitted (toNamed initially : Bool) : Bool := !(toNamed && initially)
abbrev fulfilled (marriesNamed marriesOther : Bool) : Bool := marriesNamed

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  false

theorem textualCase (n i : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 5 = ["ואם", "נשאת", "לו", "לא", "תצא"]) ∧
    (permitted n i = false ↔ n = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases i <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 4 = ["והא", "בעי", "קיומי", "לתנאה"]) ∧
    (fulfilled false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.NamedHusbandAfterTheCondition
