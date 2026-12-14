import VerifiedTalmud.Catalog
/-! 70b:10–11. The first flag marks death before nightfall; the second marks a resident who left his share to an outsider. The case reverses: death before dark does not forbid, death after dark does. -/
namespace Talmud.ResidentDiesAndLeavesHisShare
open Catalog

def paragraph10 : List String := ["איתיביה", "אחד", "מבני", "חצר", "שמת", "והניח", "רשותו", "לאחד", "מן", "השוק", "מבעוד", "יום", "אוסר", "משחשיכה", "אינו", "אוסר"]
def paragraph11 : List String := ["ואחד", "מן", "השוק", "שמת", "והניח", "רשותו", "לאחד", "מבני", "חצר", "מבעוד", "יום", "אינו", "אוסר", "משחשיכה", "אוסר"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbids (diedBeforeDark residentLeftToOutsider : Bool) : Bool := if residentLeftToOutsider then diedBeforeDark else !diedBeforeDark

theorem textualCase (d : Bool) :
    ((words.drop 10).take 6 = ["מבעוד", "יום", "אוסר", "משחשיכה", "אינו", "אוסר"]) ∧
    (forbids d true = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 16).take 4 = ["ואחד", "מן", "השוק", "שמת"]) ∧
    (forbids d false = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ResidentDiesAndLeavesHisShare
