import VerifiedTalmud.Catalog
/-! 76b:12–13. Without “from now” the condition is not met while he is alive, so a death in month 6 leaves no divorce. With “from now” the divorce takes effect retroactively once he does not return, modeled as a death in month 6 of 12; a death after the year is outside this clause. -/
namespace Talmud.DivorceFromNowIfNotBackInAYear
open Catalog

def paragraph12 : List String := ["מתני׳", "ה\"ז", "גיטך", "אם", "לא", "באתי", "מכאן", "ועד", "י\"ב", "חדש", "ומת", "בתוך", "י\"ב", "חדש", "אינו", "גט"]
def paragraph13 : List String := ["ה\"ז", "גיטך", "מעכשיו", "אם", "לא", "באתי", "מכאן", "ועד", "י\"ב", "חדש", "ומת", "בתוך", "י\"ב", "חדש", "ה\"ז", "גט"]

def words : List String := paragraph12 ++ paragraph13
abbrev validIfDiesWithin (fromNow : Bool) (monthsAtDeath : Nat) : Bool := fromNow && decide (monthsAtDeath < 12)

theorem textualCase  :
    ((words.drop 14).take 2 = ["אינו", "גט"]) ∧
    (validIfDiesWithin false 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 2 = ["גיטך", "מעכשיו"]) ∧
    (validIfDiesWithin true 6 = true ∧ validIfDiesWithin true 12 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorceFromNowIfNotBackInAYear
