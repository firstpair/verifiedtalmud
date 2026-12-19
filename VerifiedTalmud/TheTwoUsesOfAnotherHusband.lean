import VerifiedTalmud.Catalog
/-! 90b:3–4. Restrict the comparison to the baraita’s own moral characterization of this case. At the transition the first husband sends away and the second receives. This is a reading of the rhetoric. Model the two narrative branches as alternatives in this exposition, without asserting that conduct predicts death. -/
namespace Talmud.TheTwoUsesOfAnotherHusband
open Catalog

def paragraph3 : List String := ["זו", "מצוה", "מן", "התורה", "לגרשה", "שנאמר", "(דברים", "כד,", "א)", "כי", "מצא", "בה", "ערות", "וגו'", "ושלחה", "מביתו", "והלכה", "והיתה", "לאיש", "אחר", "הכתוב", "קראו", "אחר", "לומר", "שאין", "זה", "בן", "זוגו", "לראשון", "זה", "הוציא", "רשעה", "מביתו", "וזה", "הכניס", "רשעה", "לתוך", "ביתו"]
def paragraph4 : List String := ["זכה", "שני", "שלחה", "שנאמר", "ושנאה", "האיש", "האחרון", "ואם", "לאו", "קוברתו", "שנאמר", "(דברים", "כד,", "ג)", "או", "כי", "ימות", "האיש", "האחרון", "כדאי", "הוא", "במיתה", "שזה", "הוציא", "רשעה", "מביתו", "וזה", "הכניס", "רשעה", "לתוך", "ביתו"]

def words : List String := paragraph3 ++ paragraph4
inductive Husband where
  | first | second
  deriving DecidableEq
inductive Event where
  | sends | takes | dies
  deriving DecidableEq
def entry : Husband → Event
  | .first => .sends
  | .second => .takes
def endOfSecond (merits : Bool) : Event := if merits then .sends else .dies

theorem textualCase (a b : Husband) :
    ((words.drop 0).take 5 = ["זו", "מצוה", "מן", "התורה", "לגרשה"] ∧
     (words.drop 16).take 4 = ["והלכה", "והיתה", "לאיש", "אחר"] ∧
     (words.drop 29).take 9 = ["זה", "הוציא", "רשעה", "מביתו", "וזה", "הכניס", "רשעה", "לתוך", "ביתו"]) ∧
    (entry a = entry b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (merits : Bool) :
    ((words.drop 38).take 3 = ["זכה", "שני", "שלחה"] ∧
     (words.drop 45).take 3 = ["ואם", "לאו", "קוברתו"] ∧
     (words.drop 52).take 5 = ["או", "כי", "ימות", "האיש", "האחרון"]) ∧
    ((endOfSecond merits = entry .first ↔ merits = true) ∧ endOfSecond merits ≠ entry .second) := by
  refine ⟨by decide, ?_⟩
  cases merits <;> decide

end Talmud.TheTwoUsesOfAnotherHusband
