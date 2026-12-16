import VerifiedTalmud.Catalog
/-! 114b:1–2. Track the two distinguishing features invoked here, prohibition at any amount and karet. The third coordinate records general applicability. Flags describe the grounds invoked in the argument. The impurity case concerns priests with additional commandments. It is the only example outside the shared ground of the first two. -/
namespace Talmud.TheThreeExamplesAndTheirDistinctGrounds
open Catalog

def paragraph1 : List String := ["משום", "דאיסורן", "במשהו", "אבל", "דם", "דעד", "דאיכא", "רביעית", "אימא", "לא", "ואי", "אשמעינן", "דם", "משום", "דאיכא", "כרת", "אבל", "שרצים", "אימא", "לא"]
def paragraph2 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "משום", "דאיסורן", "שוה", "בכל", "אבל", "טומאה", "אימא", "לא", "ואי", "אשמעינן", "טומאה", "כהנים", "שאני", "משום", "דריבה", "בהן", "מצות", "יתרות", "אבל", "הני", "אימא", "לא", "צריכא"]

def words : List String := paragraph1 ++ paragraph2
inductive Example113 where | creeping | blood | impurity deriving DecidableEq
open Example113
def features113 : Example113 → Bool × Bool × Bool
  | creeping => (true,false,true)
  | blood => (false,true,true)
  | impurity => (false,false,false)

theorem textualCase  :
    ((words.drop 0).take 3 = ["משום", "דאיסורן", "במשהו"] ∧
     (words.drop 10).take 6 = ["ואי", "אשמעינן", "דם", "משום", "דאיכא", "כרת"] ∧
     (words.drop 16).take 4 = ["אבל", "שרצים", "אימא", "לא"]) ∧
    ((features113 creeping).1 ≠ (features113 blood).1 ∧ (features113 creeping).2.1 ≠ (features113 blood).2.1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Example113) :
    ((words.drop 24).take 4 = ["משום", "דאיסורן", "שוה", "בכל"] ∧
     (words.drop 34).take 3 = ["טומאה", "כהנים", "שאני"] ∧
     (words.drop 46).take 1 = ["צריכא"]) ∧
    ((features113 e).2.2 = false ↔ e = impurity) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheThreeExamplesAndTheirDistinctGrounds
