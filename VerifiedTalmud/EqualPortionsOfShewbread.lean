import VerifiedTalmud.Catalog
/-! 56a:1. The flag says whether the eating is of the shewbread. The shewbread. -/
namespace Talmud.EqualPortionsOfShewbread
open Catalog

def words : List String := ["תלמוד", "לומר", "(דברים", "יח,", "ח)", "חלק", "כחלק", "יאכלו", "כחלק", "עבודה", "כך", "חלק", "אכילה", "ומאי", "אכילה", "אילימא", "קרבנות", "מהתם", "נפקא", "(ויקרא", "ז,", "ט)", "לכהן", "המקריב", "אותה", "לו", "תהיה", "אלא", "לחם", "הפנים"]

abbrev shared2932 (shewbread : Bool) : Bool := shewbread

theorem textualCase  :
    ((words.drop 5).take 8 = ["חלק", "כחלק", "יאכלו", "כחלק", "עבודה", "כך", "חלק", "אכילה"]) ∧
    (shared2932 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 3 = ["אלא", "לחם", "הפנים"]) ∧
    (shared2932 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EqualPortionsOfShewbread
