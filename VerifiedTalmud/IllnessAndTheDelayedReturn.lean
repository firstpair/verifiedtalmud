import VerifiedTalmud.Catalog
/-! 27a:8–9. A vow impeded by circumstances beyond one’s control, such as his own or his son’s illness or a river, is released. The first flag marks such an impediment, the second a free refusal. The mishna rules that a bill given “from now if I do not come within twelve months” takes effect when he dies within the twelve months, although he was prevented; the Gemara asks how this fits Rava. The flags mark his return and an impediment. -/
namespace Talmud.IllnessAndTheDelayedReturn
open Catalog

def paragraph8 : List String := ["וכי", "תימא", "קטלא", "שאני", "והתנן", "נדרי", "אונסין", "הדירו", "חבירו", "שיאכל", "אצלו", "וחלה", "הוא", "או", "שחלה", "בנו", "או", "שעיכבו", "נהר", "הרי", "אלו", "נדרי", "אונסין"]
def paragraph9 : List String := ["ולרבא", "מאי", "שנא", "מהא", "דתנן", "הרי", "זה", "גיטיך", "מעכשיו", "אם", "לא", "באתי", "מכאן", "עד", "י\"ב", "חדש", "ומת", "בתוך", "י\"ב", "חדש", "הרי", "זה", "גט", "אמאי", "והא", "מינס", "איתניס", "אמרי", "דלמא", "שאני", "התם"]

def words : List String := paragraph8 ++ paragraph9
abbrev vowBinding (prevented refusedFreely : Bool) : Bool := refusedFreely && !prevented
abbrev divorceTakes (cameBack prevented : Bool) : Bool := !cameBack

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 23).take 1 = ["ולרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 9 = ["הדירו", "חבירו", "שיאכל", "אצלו", "וחלה", "הוא", "או", "שחלה", "בנו"]) ∧
    (vowBinding true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 43).take 7 = ["הרי", "זה", "גט", "אמאי", "והא", "מינס", "איתניס"]) ∧
    (divorceTakes false true = true ∧ divorceTakes true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IllnessAndTheDelayedReturn
