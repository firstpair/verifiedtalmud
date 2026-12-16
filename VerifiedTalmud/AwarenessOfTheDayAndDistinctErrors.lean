import VerifiedTalmud.Catalog
/-! 69b:10. This heading resumes the mishna. Follow the explanation on 70a for one Shabbat. Compare ignorance of the day with a separate mistake for each distinct primary labor while aware of the day. Once there is at least one labor, another independently mistaken category changes the aware count. A single mistaken day still gives one error. -/
namespace Talmud.AwarenessOfTheDayAndDistinctErrors
open Catalog

def words : List String := ["היודע", "שהוא", "שבת:"]

abbrev errors851 (knowsDay : Bool) (kinds : Nat) := if knowsDay then kinds else min kinds 1

theorem textualCase (n : Nat) :
    ((words.drop 0).take 3 = ["היודע", "שהוא", "שבת:"]) ∧
    (errors851 false n < errors851 true n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [errors851] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 0).take 3 = ["היודע", "שהוא", "שבת:"]) ∧
    (0 < n → errors851 false (n+1) = errors851 false n ∧ errors851 true (n+1) = errors851 true n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [errors851] <;> omega

end Talmud.AwarenessOfTheDayAndDistinctErrors
