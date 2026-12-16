import VerifiedTalmud.Catalog
/-! 70a:1. The textual restriction excludes a daughter even if other proposed conditions are assumed. The phrase sets one necessary condition. The model keeps the remaining requirements independent. -/
namespace Talmud.TheTextualLimitOnTheRebelliousChild
open Catalog

def words : List String := ["שהכל", "מצויין", "אצלה", "בעבירה", "אלא", "גזירת", "הכתוב", "היא", "בן", "ולא", "בת:"]

abbrev scope461 (son otherConditions : Bool) := son && otherConditions

theorem textualCase (c : Bool) :
    ((words.drop 4).take 7 = ["אלא", "גזירת", "הכתוב", "היא", "בן", "ולא", "בת:"]) ∧
    (scope461 false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 8).take 3 = ["בן", "ולא", "בת:"]) ∧
    (scope461 true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheTextualLimitOnTheRebelliousChild
