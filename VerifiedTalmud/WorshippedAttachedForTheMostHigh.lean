import VerifiedTalmud.Catalog
/-! 46b:1–2. The flags mark that worship of an attached object disqualifies it for the Most High and that the object was worshipped. The disqualification follows only if the first side is accepted. The flags mark that the first side holds and that items facilitating an offering are like the offering. Only if both hold is a worshipped facilitator, such as the altar, unfit. -/
namespace Talmud.WorshippedAttachedForTheMostHigh
open Catalog

def paragraph1 : List String := ["יש", "נעבד", "במחובר", "אצל", "גבוה", "או", "אין", "נעבד", "במחובר", "אצל", "גבוה"]
def paragraph2 : List String := ["את\"ל", "יש", "נעבד", "במחובר", "אצל", "גבוה", "מכשירי", "קרבן", "כקרבן", "דמו", "או", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev unfitForHigh (attachedRule worshipped : Bool) : Bool := attachedRule && worshipped
abbrev facilitatorUnfit (attachedRule likeOffering : Bool) : Bool := attachedRule && likeOffering

theorem textualCase (a w : Bool) :
    ((words.drop 0).take 5 = ["יש", "נעבד", "במחובר", "אצל", "גבוה"]) ∧
    (unfitForHigh a w = true ↔ a = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (a l : Bool) :
    ((words.drop 17).take 6 = ["מכשירי", "קרבן", "כקרבן", "דמו", "או", "לא"]) ∧
    (facilitatorUnfit a l = true ↔ a = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.WorshippedAttachedForTheMostHigh
