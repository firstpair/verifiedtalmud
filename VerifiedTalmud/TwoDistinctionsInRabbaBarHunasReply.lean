import VerifiedTalmud.Catalog
/-! 18a:7–8. Classify only the distinction made in this reconciliation. Single is false for the pair of teeth. Number is irrelevant to this second contrast, which turns on attachment. -/
namespace Talmud.TwoDistinctionsInRabbaBarHunasReply
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "בר", "הונא", "שן", "תלושה", "וצפורן", "תלושה", "מותר", "לשחוט", "בה", "לכתחלה", "והא", "אנן", "תנן", "חוץ", "ממגל", "קציר", "והמגירה", "והשינים", "והצפורן", "מפני", "שהן", "חונקין"]
def paragraph8 : List String := ["שן", "אשן", "לא", "קשיא", "הא", "בחדא", "הא", "בתרתי", "צפורן", "אצפורן", "לא", "קשיא", "הא", "בתלושה", "הא", "במחוברת:"]

def words : List String := paragraph7 ++ paragraph8
inductive Subject where | tooth | nail deriving DecidableEq
abbrev meets (s : Subject) (single detached : Bool) := match s with | .tooth => single && detached | .nail => detached

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 4 = ["אמר", "רבה", "בר", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 4).take 4 = ["שן", "תלושה", "וצפורן", "תלושה"] ∧
     (words.drop 24).take 8 = ["שן", "אשן", "לא", "קשיא", "הא", "בחדא", "הא", "בתרתי"]) ∧
    (meets .tooth s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 32).take 8 = ["צפורן", "אצפורן", "לא", "קשיא", "הא", "בתלושה", "הא", "במחוברת:"]) ∧
    (meets .nail s d = d ∧ meets .nail s d = meets .nail (!s) d) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.TwoDistinctionsInRabbaBarHunasReply
