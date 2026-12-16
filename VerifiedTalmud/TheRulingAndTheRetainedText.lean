import VerifiedTalmud.Catalog
/-! 35b:1. The second component represents the prohibition of benefit at issue in the discussion on 35a. The retraction changes its status. The first component records the earlier mishna formulation. Transmission preserves it even when it no longer expresses the revised opinion. -/
namespace Talmud.TheRulingAndTheRetainedText
open Catalog

def words : List String := ["כאן", "קודם", "חזרה", "כאן", "לאחר", "חזרה", "ומשנה", "לא", "זזה", "ממקומה"]

abbrev version467 (afterChange : Bool) := (true, !afterChange)

theorem textualCase (a : Bool) :
    ((words.drop 0).take 6 = ["כאן", "קודם", "חזרה", "כאן", "לאחר", "חזרה"]) ∧
    ((version467 a).2 ≠ (version467 (!a)).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ומשנה", "לא", "זזה", "ממקומה"]) ∧
    ((version467 false).1 = (version467 true).1 ∧ (version467 true).1 ≠ (version467 true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRulingAndTheRetainedText
