import VerifiedTalmud.Catalog
/-! 14b:15. Asked. Neither. -/
namespace Talmud.FifthAndAnalogy
open Catalog

def words : List String := ["איבעיא", "להו", "רבנן", "אית", "להו", "גזירה", "שוה", "ומפקין", "ליה", "לחומש", "או", "דלמא", "לית", "להו", "גזירה", "שוה", "ולית", "להו", "לחומש"]

abbrev asked5126 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 8 = ["רבנן", "אית", "להו", "גזירה", "שוה", "ומפקין", "ליה", "לחומש"]) ∧
    (asked5126 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["או", "דלמא", "לית", "להו", "גזירה", "שוה", "ולית", "להו", "לחומש"]) ∧
    (asked5126 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifthAndAnalogy
