import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 80a:2–3. Provided it does not graze with the flock but is tied to the legs of the bed; raising them is forbidden. The flags mark raising and tying. The question was about keeping them for a while, not raising them, since the mishna forbids raising; the flags mark raising and tying. -/
namespace Talmud.KeepingSmallCattleTiedToTheBed
open Catalog

def paragraph2 : List String := ["שאלו", "תלמידיו", "את", "ר\"ג", "מהו", "לגדל", "אמר", "להן", "מותר", "והתנן", "אין", "מגדלין"]
def paragraph3 : List String := ["אלא", "הכי", "קא", "בעו", "מיניה", "מהו", "לשהות", "אמר", "להן", "מותר", "ובלבד", "שלא", "תצא", "ותרעה", "בעדר", "אלא", "קושרה", "בכרעי", "המטה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayKeep (raising tiedToBed : Bool) : Bool := !raising && tiedToBed


def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((paragraph2.drop 3).take 1 = ["ר\"ג"]) else
  false

theorem textualCase (r t : Bool) :
    (participant «rabban-gamliel» = true) ∧
    (((words.drop 22).take 9 = ["ובלבד", "שלא", "תצא", "ותרעה", "בעדר", "אלא", "קושרה", "בכרעי", "המטה:"]) ∧
    (mayKeep false true = true ∧ mayKeep r false = false ∧ mayKeep true t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

theorem consequence (x : Bool) :
    (participant «rabban-gamliel» = true) ∧
    (((words.drop 12).take 7 = ["אלא", "הכי", "קא", "בעו", "מיניה", "מהו", "לשהות"]) ∧
    (mayKeep true true = false ∧ mayKeep false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.KeepingSmallCattleTiedToTheBed
