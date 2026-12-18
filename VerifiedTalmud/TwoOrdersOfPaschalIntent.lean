import VerifiedTalmud.Catalog
/-! 59b:11–12. The four flags record exclusively Paschal intent in the four rites in order. Consider only this defect. True denotes Paschal intent and false denotes peace-offering intent. Test both orders within one rite with the other rites fixed. -/
namespace Talmud.TwoOrdersOfPaschalIntent
open Catalog

def paragraph11 : List String := ["מתני׳", "הפסח", "ששחטו", "שלא", "לשמו", "וקבל", "והלך", "וזרק", "שלא", "לשמו", "או", "לשמו", "ושלא", "לשמו", "או", "שלא", "לשמו", "ולשמו", "פסול"]
def paragraph12 : List String := ["כיצד", "לשמו", "ושלא", "לשמו", "לשם", "פסח", "ולשם", "שלמים", "שלא", "לשמו", "ולשמו", "לשם", "שלמים", "ולשם", "פסח:"]

def words : List String := paragraph11 ++ paragraph12
abbrev defect1972 (a b c d : Bool) := !a || !b || !c || !d

theorem textualCase (b c d : Bool) :
    ((words.drop 1).take 9 = ["הפסח", "ששחטו", "שלא", "לשמו", "וקבל", "והלך", "וזרק", "שלא", "לשמו"]) ∧
    (defect1972 false b c d ≠ defect1972 true b c d ↔ b = true ∧ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> cases d <;> decide

theorem consequence (x b c d : Bool) :
    ((words.drop 23).take 11 = ["לשם", "פסח", "ולשם", "שלמים", "שלא", "לשמו", "ולשמו", "לשם", "שלמים", "ולשם", "פסח:"]) ∧
    ((defect1972 (x && !x) b c d && defect1972 (!x && x) b c d) = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.TwoOrdersOfPaschalIntent
