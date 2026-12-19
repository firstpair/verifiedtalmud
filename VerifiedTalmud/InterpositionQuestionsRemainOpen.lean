import VerifiedTalmud.Catalog
/-! 19a:17–18. The question in Rava’s series is left open here. An absent answer is distinct from a finding that something does not interpose. An independent thread certainly intervenes. The reformulation leaves the dangling thread and the hand unresolved. -/
namespace Talmud.InterpositionQuestionsRemainOpen
open Catalog

def paragraph17 : List String := ["הכניס", "ידו", "לתוך", "חיקו", "מהו", "גופו", "מי", "חייץ", "או", "לא"]
def paragraph18 : List String := ["נימא", "מהו", "שתחוץ", "נימא", "ודאי", "חייצא", "אלא", "נימא", "מדולדלת", "מהו"]

def words : List String := paragraph17 ++ paragraph18
def context19ap12 : List String := ["בעי", "רבא", "נכנסה", "לו", "רוח", "בבגדו", "מהו", "על", "בשרו", "בעינן", "והא", "ליכא", "או", "דלמא", "דרך", "לבישה", "בכך"]
inductive Barrier where
  | hand | looseThread | hangingThread
  deriving DecidableEq
def adjudicated : Barrier → Option Bool
  | .looseThread => some true
  | _ => none
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context19ap12.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["הכניס", "ידו", "לתוך", "חיקו", "מהו"] ∧
     (words.drop 5).take 5 = ["גופו", "מי", "חייץ", "או", "לא"]) ∧
    (adjudicated .hand = none ∧ adjudicated .hand ≠ some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Barrier) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["נימא", "ודאי", "חייצא", "אלא", "נימא", "מדולדלת", "מהו"]) ∧
    ((adjudicated x = some true ↔ x = .looseThread) ∧ (adjudicated x = none ↔ x = .hand ∨ x = .hangingThread)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.InterpositionQuestionsRemainOpen
