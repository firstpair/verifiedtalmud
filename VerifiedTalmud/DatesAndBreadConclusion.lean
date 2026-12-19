import VerifiedTalmud.Catalog
/-! 12a:19–22. The passage treats that scenario as another instance of the question. The second argument is the food named at the end, assuming the opening was mistaken. Because dates nourish, even finishing with the bread formula suffices after the fact. The two possible endings here both suffice for dates. -/
namespace Talmud.DatesAndBreadConclusion
open Catalog

def paragraph19 : List String := ["ת\"ש", "מסיפא", "כללו", "של", "דבר", "הכל", "הולך", "אחר", "החתום", "כללו", "של", "דבר", "לאתויי", "מאי", "לאו", "לאתויי", "הא", "דאמרן"]
def paragraph20 : List String := ["לא", "לאתויי", "נהמא", "ותמרי", "ה\"ד", "אילימא", "דאכל", "נהמא", "וקסבר", "דתמרי", "אכל", "ופתח", "אדעתא", "דתמרי", "וסיים", "בדנהמא", "היינו", "בעיין"]
def paragraph21 : List String := ["לא", "צריכא", "כגון", "דאכל", "תמרי", "וקסבר", "נהמא", "אכל", "ופתח", "בדנהמא", "וסיים", "בדתמרי", "[יצא]", "דאפילו", "סיים", "בדנהמא", "נמי", "יצא"]
def paragraph22 : List String := ["מאי", "טעמא", "דתמרי", "נמי", "מיזן", "זייני:"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
inductive Food where
  | bread | dates
  deriving DecidableEq
inductive Verdict where
  | sufficient | openHere
  deriving DecidableEq
def assessment : Food → Food → Verdict
  | .dates, _ => .sufficient
  | .bread, _ => .openHere

theorem textualCase  :
    ((words.drop 5).take 4 = ["הכל", "הולך", "אחר", "החתום"] ∧
     (words.drop 24).take 5 = ["דאכל", "נהמא", "וקסבר", "דתמרי", "אכל"] ∧
     (words.drop 34).take 2 = ["היינו", "בעיין"]) ∧
    (assessment .bread .bread = .openHere) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (ending : Food) :
    ((words.drop 39).take 5 = ["דאכל", "תמרי", "וקסבר", "נהמא", "אכל"] ∧
     (words.drop 49).take 5 = ["דאפילו", "סיים", "בדנהמא", "נמי", "יצא"] ∧
     (words.drop 56).take 4 = ["דתמרי", "נמי", "מיזן", "זייני:"]) ∧
    (assessment .dates ending = .sufficient) := by
  refine ⟨by decide, ?_⟩
  cases ending <;> decide

end Talmud.DatesAndBreadConclusion
