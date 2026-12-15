import VerifiedTalmud.Catalog
/-! 78b:1. For a substance about which the person is not particular, the passage distinguishes complete coverage from coverage of a majority. The name alone does not identify which Rav Kahana. The text treats the womb as the natural place of growth, so the ordinary coverage distinction does not create a ritual interposition here. -/
namespace Talmud.GrowthAndTheCompleteInterposition
open Catalog

def words : List String := ["והא", "אמר", "רב", "כהנא", "לא", "שנו", "אלא", "רובו", "אבל", "כולו", "חוצץ", "שאני", "עובר", "דהיינו", "רביתיה"]

abbrev interposes (complete naturalGrowth : Bool) := complete && !naturalGrowth

theorem textualCase (c : Bool) :
    ((words.drop 4).take 7 = ["לא", "שנו", "אלא", "רובו", "אבל", "כולו", "חוצץ"]) ∧
    (interposes c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 11).take 4 = ["שאני", "עובר", "דהיינו", "רביתיה"]) ∧
    (interposes c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GrowthAndTheCompleteInterposition
