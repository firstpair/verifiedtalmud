import VerifiedTalmud.Catalog
/-! 104b:6–7. The five meal offerings apply only to an unspecified pledge; if he specified another kind he brings it. The first flag is a specified pledge; the second another kind. No; though two may bring a burnt offering together. The first flag is a burnt offering; the second a tenth of meal offering. -/
namespace Talmud.TwoDoNotPledgeATenth
open Catalog

def paragraph6 : List String := ["פשיטא", "מהו", "דתימא", "מנחת", "נדבה", "גלי", "בה", "רחמנא", "הני", "חמשה", "מנחות", "אין", "טפי", "לא", "קא", "משמע", "לן", "הני", "מילי", "בסתמא", "אבל", "היכא", "דפריש", "פריש:"]
def paragraph7 : List String := ["אין", "שנים", "מתנדבין:", "מאי", "טעמא", "אילימא", "משום", "דכתיב", "(ויקרא", "ב,", "א)", "תקריב", "עולה", "נמי", "הא", "כתיב", "(ויקרא", "א,", "ב)", "יקריב"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayBring (specified extraKind : Bool) : Bool := specified || !extraKind
abbrev jointPledge (burnt : Bool) (mealTenth : Bool) : Bool := burnt || !mealTenth

theorem textualCase (k : Bool) :
    ((words.drop 17).take 7 = ["הני", "מילי", "בסתמא", "אבל", "היכא", "דפריש", "פריש:"]) ∧
    (mayBring true k = true ∧ mayBring false true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (m : Bool) :
    ((words.drop 24).take 3 = ["אין", "שנים", "מתנדבין:"]) ∧
    (jointPledge false true = false ∧ jointPledge true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoDoNotPledgeATenth
