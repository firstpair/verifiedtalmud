import VerifiedTalmud.Catalog
/-! 55a:7–8. The first number is the ma’a in a sela (twenty-four), the second the overcharge. Four ma’a out of twenty-four is a sixth, the measure of exploitation; the claim for a judges’ oath is two ma’a. The list names the five cases of the mishna: admission to part of a claim, betrothal, misuse of consecrated property, a found item, and robbery with an oath. The mishna counts five. -/
namespace Talmud.FivePerutotAndFourSilver
open Catalog

def paragraph7 : List String := ["מתני׳", "האונאה", "ארבעה", "כסף", "והטענה", "שתי", "כסף", "וההודאה", "שוה", "פרוטה"]
def paragraph8 : List String := ["חמש", "פרוטות", "הן", "ההודאה", "שוה", "פרוטה", "והאשה", "מתקדשת", "בשוה", "פרוטה", "והנהנה", "בשוה", "פרוטה", "מן", "ההקדש", "מעל", "והמוצא", "שוה", "פרוטה", "חייב", "להכריז", "והגוזל", "את", "חבירו", "שוה", "פרוטה", "ונשבע", "לו", "יוליכנו", "אחריו", "אפילו", "למדי:"]

def words : List String := paragraph7 ++ paragraph8
abbrev exploitationShare (sela overcharge : Nat) : Bool := decide (overcharge * 6 = sela)
abbrev perutahCases : List String := ["admission", "betrothal", "misuse", "lost item", "robbery"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["מתני׳", "האונאה", "ארבעה", "כסף", "והטענה", "שתי", "כסף"]) ∧
    (exploitationShare 24 4 = true ∧ exploitationShare 24 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 10 = ["חמש", "פרוטות", "הן", "ההודאה", "שוה", "פרוטה", "והאשה", "מתקדשת", "בשוה", "פרוטה"]) ∧
    (perutahCases.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FivePerutotAndFourSilver
