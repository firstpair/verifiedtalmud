import VerifiedTalmud.Catalog
/-! 114a:13–14, 114a:15, 114a:16. Compare direct provision by an adult with an additional duty to stop an independent act. Both food texts are answered with the narrower reading. Use the same distinction for causing impurity. Varying failure to intervene does not change the direct-action test. The continuation distinguishes the minimal quantity, the stated penalty and special duties of priests. Assign each case its cited distinguishing ground and test that they do not coincide. -/
namespace Talmud.ThreeWarningsAboutDirectAction
open Catalog

def paragraph13 : List String := ["ת\"ש", "(ויקרא", "יא,", "מב)", "לא", "תאכלום", "כי", "שקץ", "הם", "לא", "תאכילום", "להזהיר", "הגדולים", "על", "הקטנים", "מאי", "לאו", "דאמר", "להו", "לא", "תאכלו", "לא", "דלא", "ליספו", "ליה", "בידים"]
def paragraph14 : List String := ["תא", "שמע", "(ויקרא", "יז,", "יב)", "כל", "נפש", "מכם", "לא", "תאכל", "דם", "להזהיר", "הגדולים", "על", "הקטנים", "מאי", "לאו", "דאמרי", "להו", "לא", "תאכלו", "לא", "דלא", "ליספו", "להו", "בידים"]
def paragraph15 : List String := ["ת\"ש", "(ויקרא", "כא,", "א)", "אמור", "ואמרת", "להזהיר", "גדולים", "על", "הקטנים", "מאי", "לאו", "דאמר", "להו", "לא", "תיטמו", "לא", "דלא", "ליטמו", "להו", "בידים"]
def paragraph16 : List String := ["וצריכי", "דאי", "אשמעינן", "שקצים"]
def context114bp1 : List String := ["משום", "דאיסורן", "במשהו", "אבל", "דם", "דעד", "דאיכא", "רביעית", "אימא", "לא", "ואי", "אשמעינן", "דם", "משום", "דאיכא", "כרת", "אבל", "שרצים", "אימא", "לא"]
def context114bp2 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "משום", "דאיסורן", "שוה", "בכל", "אבל", "טומאה", "אימא", "לא", "ואי", "אשמעינן", "טומאה", "כהנים", "שאני", "משום", "דריבה", "בהן", "מצות", "יתרות", "אבל", "הני", "אימא", "לא", "צריכא"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

inductive TextCase where
  | creatures | blood | impurity
  deriving DecidableEq
def reached (direct omission broad : Bool) := direct || (broad && omission)
def feature : TextCase → String
  | .creatures => "משהו"
  | .blood => "כרת"
  | .impurity => "מצות יתרות"

theorem twoFoods (a o : Bool) :
    ((words.drop 21).take 5 = ["לא", "דלא", "ליספו", "ליה", "בידים"] ∧
     (words.drop 47).take 5 = ["לא", "דלא", "ליספו", "להו", "בידים"]) ∧
    (reached a o true ≠ reached a o false ↔ a = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem priestlyCase (a o : Bool) :
    ((words.drop 68).take 5 = ["לא", "דלא", "ליטמו", "להו", "בידים"]) ∧
    (reached a true false = reached a false false ∧ reached a o false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem threeDistinctGrounds (a b : TextCase) :
    ((context114bp1.drop 0).take 3 = ["משום", "דאיסורן", "במשהו"] ∧
     (context114bp1.drop 13).take 3 = ["משום", "דאיכא", "כרת"] ∧
     (context114bp2.drop 15).take 7 = ["כהנים", "שאני", "משום", "דריבה", "בהן", "מצות", "יתרות"] ∧
     (words.drop 73).take 4 = ["וצריכי", "דאי", "אשמעינן", "שקצים"]) ∧
    (feature a = feature b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeWarningsAboutDirectAction
