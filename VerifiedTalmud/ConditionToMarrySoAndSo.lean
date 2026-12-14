import VerifiedTalmud.Catalog
/-! 84a:10–11. The flags mark Rava’s view and the named man. Rava forbids both the named man and anyone else. The flags mark marriage to the named man and a condition not yet fulfilled. If she married him she stays; if she married another while the condition still waits, she must leave. -/
namespace Talmud.ConditionToMarrySoAndSo
open Catalog

def paragraph10 : List String := ["אלא", "אמר", "רבא", "הרי", "זו", "לא", "תנשא", "לא", "לו", "ולא", "לאחר", "לו", "לא", "תנשא", "שמא", "יאמרו", "נשותיהם", "נותנין", "במתנה", "לאחר", "לא", "תנשא", "דבעיא", "קיומיה", "לתנאה"]
def paragraph11 : List String := ["ואם", "נשאת", "לו", "לא", "תצא", "דמשום", "גזרה", "לא", "מפקינן", "לאחר", "תצא", "דבעיא", "לקיומיה", "לתנאה"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayMarryAtFirst (followsRava toNamedMan : Bool) := !followsRava && !toNamedMan
abbrev mustLeave (marriedNamedMan conditionStillPending : Bool) := !marriedNamedMan && conditionStillPending

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 8 = ["הרי", "זו", "לא", "תנשא", "לא", "לו", "ולא", "לאחר"]) ∧
    (mayMarryAtFirst true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 5 = ["לאחר", "תצא", "דבעיא", "לקיומיה", "לתנאה"]) ∧
    (mustLeave true p = false ∧ mustLeave false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ConditionToMarrySoAndSo
