import VerifiedTalmud.Catalog
/-! 9b:7. The first flag marks that the festival has passed, the second that he sacrificed. Once the festival has passed he cannot make it up. “That which is crooked cannot be made straight”: while the festival lasts he can still offer. -/
namespace Talmud.CrookedThatCannotBeStraightened
open Catalog

def words : List String := ["עבר", "הרגל", "ולא", "חג", "אינו", "חייב", "באחריותו", "ועל", "זה", "נאמר", "מעוות", "לא", "יוכל", "לתקון", "וחסרון", "לא", "יוכל", "להימנות:"]

abbrev canMakeUp (festivalPassed sacrificed : Bool) := sacrificed || !festivalPassed

theorem textualCase (s : Bool) :
    ((words.drop 4).take 3 = ["אינו", "חייב", "באחריותו"]) ∧
    (canMakeUp true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p s : Bool) :
    ((words.drop 10).take 4 = ["מעוות", "לא", "יוכל", "לתקון"]) ∧
    (canMakeUp p s = true ↔ (s = true ∨ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.CrookedThatCannotBeStraightened
