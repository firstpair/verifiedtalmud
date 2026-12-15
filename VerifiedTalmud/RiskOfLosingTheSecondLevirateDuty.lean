import VerifiedTalmud.Catalog
/-! 26a:21–23. Two brothers have died and the brother marrying one sister cannot marry the other. Count eligible brothers remaining. With three brothers failure is certain. With four the concern arises only with an additional loss. -/
namespace Talmud.RiskOfLosingTheSecondLevirateDuty
open Catalog

def paragraph21 : List String := ["לעולם", "אימא", "לך", "אין", "זיקה", "ומשום", "דקסבר", "אסור", "לבטל", "מצות", "יבמין", "דלמא", "אדמייבם", "חד", "מיית", "אידך", "וקמבטל", "מצות", "יבמין"]
def paragraph22 : List String := ["אי", "הכי", "תלתא", "נמי"]
def paragraph23 : List String := ["לא", "מיבעיא", "קאמרינן", "לא", "מיבעיא", "תלתא", "דודאי", "בטלה", "מצות", "יבמין", "אבל", "ד'", "למיתה", "לא", "חיישינן", "קמ\"ל"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev available (brothers losses : Nat) := brothers - 2 - 1 - losses

theorem textualCase  :
    ((words.drop 11).take 8 = ["דלמא", "אדמייבם", "חד", "מיית", "אידך", "וקמבטל", "מצות", "יבמין"]) ∧
    (available 4 0 = 1 ∧ available 4 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 26).take 13 = ["לא", "מיבעיא", "תלתא", "דודאי", "בטלה", "מצות", "יבמין", "אבל", "ד'", "למיתה", "לא", "חיישינן", "קמ\"ל"]) ∧
    (available 3 n = 0 ∧ (available 4 n = 0 ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  unfold available
  omega

end Talmud.RiskOfLosingTheSecondLevirateDuty
