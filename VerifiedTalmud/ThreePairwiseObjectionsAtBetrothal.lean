import VerifiedTalmud.Catalog
/-! 5a:12–15. Record the three proposed distinctions in order, substantial benefit, wider acquisition uses, and a marital precedent for compulsion. For each pair the feature they share is just the one missing in the target. These are properties in the argument, not instructions. Allow the cited servant transaction when the comparison is unrestricted. Restricting attention to marital cases changes only money’s entry in this argument. -/
namespace Talmud.ThreePairwiseObjectionsAtBetrothal
open Catalog

def paragraph12 : List String := ["חדא", "מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי", "הי", "תיתי", "לא", "ליכתוב", "רחמנא", "בשטר", "ותיתי", "מהנך", "מה", "להנך", "שכן", "הנאתן", "מרובה"]
def paragraph13 : List String := ["לא", "ניכתוב", "רחמנא", "בביאה", "ותיתי", "מהנך", "מה", "להנך", "שכן", "קנינן", "מרובה"]
def paragraph14 : List String := ["לא", "ניכתוב", "רחמנא", "בכסף", "ותיתי", "מהנך", "מה", "להנך", "שכן", "ישנן", "בע\"כ"]
def paragraph15 : List String := ["וכ\"ת", "כסף", "נמי", "בע\"כ", "באמה", "העבריה", "באישות", "מיהא", "לא", "אשכחן:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
inductive Method where
  | money | document | unionAct
  deriving DecidableEq
def features : Method → Bool × Bool × Bool
  | .money => (true, true, false)
  | .document => (false, true, true)
  | .unionAct => (true, false, true)
def canCompelExample (marital : Bool) (m : Method) :=
  (features m).2.2 || (!marital && m == .money)

theorem textualCase (m : Method) :
    ((words.drop 4).take 3 = ["תיתי", "חדא", "מתרתי"] ∧
     (words.drop 17).take 3 = ["שכן", "הנאתן", "מרובה"] ∧
     (words.drop 28).take 3 = ["שכן", "קנינן", "מרובה"] ∧
     (words.drop 39).take 3 = ["שכן", "ישנן", "בע\"כ"]) ∧
    (((features m).1 = false ↔ m = .document) ∧ ((features m).2.1 = false ↔ m = .unionAct) ∧ ((features m).2.2 = false ↔ m = .money)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Method) :
    ((words.drop 43).take 5 = ["כסף", "נמי", "בע\"כ", "באמה", "העבריה"] ∧
     (words.drop 48).take 4 = ["באישות", "מיהא", "לא", "אשכחן:"]) ∧
    (canCompelExample false m ≠ canCompelExample true m ↔ m = .money) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThreePairwiseObjectionsAtBetrothal
