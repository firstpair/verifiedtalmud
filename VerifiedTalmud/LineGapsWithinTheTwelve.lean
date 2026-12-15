import VerifiedTalmud.Catalog
/-! 13b:11. Count only interior boundaries using blank lines. Twelve books have eleven such boundaries. Group Torah and ordinary prophetic boundaries together. Exclude the separate page transition case. -/
namespace Talmud.LineGapsWithinTheTwelve
open Catalog

def words : List String := ["בין", "חומש", "לחומש", "של", "תורה", "ארבעה", "שיטין", "וכן", "בין", "כל", "נביא", "לנביא", "ובנביא", "של", "שנים", "עשר", "ג'", "שיטין", "ומסיים", "מלמטה", "ומתחיל", "מלמעלה"]

abbrev blankLines (ordinary twelve : Nat) := 4 * ordinary + 3 * twelve

theorem textualCase (n : Nat) :
    ((words.drop 0).take 18 = ["בין", "חומש", "לחומש", "של", "תורה", "ארבעה", "שיטין", "וכן", "בין", "כל", "נביא", "לנביא", "ובנביא", "של", "שנים", "עשר", "ג'", "שיטין"]) ∧
    (blankLines n 11 + 11 = blankLines (n+11) 0) := by
  refine ⟨by decide, ?_⟩
  unfold blankLines
  omega

theorem consequence (a b : Nat) :
    ((words.drop 5).take 2 = ["ארבעה", "שיטין"] ∧
     (words.drop 12).take 6 = ["ובנביא", "של", "שנים", "עשר", "ג'", "שיטין"]) ∧
    (blankLines a b = 3 * (a+b) + a) := by
  refine ⟨by decide, ?_⟩
  unfold blankLines
  omega

end Talmud.LineGapsWithinTheTwelve
