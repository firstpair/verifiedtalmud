import VerifiedTalmud.Catalog
/-! 17b:1. The first speaker at the end of 17a values avoiding temptation. Without temptation that rationale holds independently of resistance. The dialogue does not identify which sage spoke first. The hope of reward for resistance presupposes both a temptation and overcoming it. This is the proposed motive, not an assertion of reward received. -/
namespace Talmud.TheTwoMotivesForChoosingAPath
open Catalog

def words : List String := ["דנכיס", "יצריה", "א\"ל", "אידך", "ניזיל", "אפיתחא", "דבי", "זונות", "ונכפייה", "ליצרין", "ונקבל", "אגרא", "כי", "מטו", "התם", "חזינהו", "[לזונות]", "איתכנעו", "מקמייהו"]

abbrev reason460 (avoid temptation overcome : Bool) := if avoid then !temptation else temptation && overcome

theorem textualCase (r : Bool) :
    ((words.drop 0).take 2 = ["דנכיס", "יצריה"]) ∧
    (reason460 true false r = true ∧ reason460 false false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t r : Bool) :
    ((words.drop 8).take 4 = ["ונכפייה", "ליצרין", "ונקבל", "אגרא"]) ∧
    (reason460 false t r = true ↔ t = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.TheTwoMotivesForChoosingAPath
