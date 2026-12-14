import VerifiedTalmud.Catalog
/-! 73b:15–16. The prohibition comes from “within your gates you shall eat it”, a negative derived from a positive command, which counts as a positive command. So there is no flogging, yet eating is forbidden. The first flag marks a difference that applies, the second that the mishna states it. A difference that applies but is not stated shows that the tanna left cases out. -/
namespace Talmud.FirstFruitsEatenImpure
open Catalog

def paragraph15 : List String := ["ואוכלן", "בטומאת", "עצמן", "לוקה", "מה", "שאין", "כן", "בתרומה", "מילקא", "הוא", "דלא", "לקי", "הא", "איסורא", "איכא", "מנלן", "אמר", "קרא", "בשעריך", "תאכלנו", "לזה", "ולא", "לאחר", "ולאו", "הבא", "מכלל", "עשה", "עשה"]
def paragraph16 : List String := ["אמר", "רב", "אשי", "מרישא", "נמי", "שמעת", "מינה", "דתנא", "ושייר", "מדלא", "קתני"]

def words : List String := paragraph15 ++ paragraph16
abbrev flogged (explicitNegative eatsImpure : Bool) := explicitNegative && eatsImpure
abbrev forbiddenToEat (fromNegative fromPositive : Bool) := fromNegative || fromPositive
abbrev taughtAndOmitted (ruleApplies ruleStated : Bool) := ruleApplies && !ruleStated

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 28).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 23).take 5 = ["ולאו", "הבא", "מכלל", "עשה", "עשה"]) ∧
    (flogged false true = false ∧ forbiddenToEat false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 31).take 6 = ["מרישא", "נמי", "שמעת", "מינה", "דתנא", "ושייר"]) ∧
    (taughtAndOmitted a s = true ↔ (a = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.FirstFruitsEatenImpure
