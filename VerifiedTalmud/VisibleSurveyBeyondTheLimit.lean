import VerifiedTalmud.Catalog
/-! 58b:9. Measure positions along one outward direction. Include the boundary itself. Model Rav Kahana’s concern by extending the known limit to include the observed site. His generation is unspecified. -/
namespace Talmud.VisibleSurveyBeyondTheLimit
open Catalog

def words : List String := ["ובלבד", "שלא", "יצא", "חוץ", "לתחום:", "מאי", "טעמא", "אמר", "רב", "כהנא", "גזירה", "שמא", "יאמרו", "מדת", "תחומין", "באה", "לכאן:"]

abbrev permitted (spot boundary : Nat) := spot ≤ boundary
abbrev inferred (spot boundary : Nat) := max spot boundary

theorem textualCase (b : Nat) :
    ((words.drop 0).take 5 = ["ובלבד", "שלא", "יצא", "חוץ", "לתחום:"]) ∧
    (permitted b b ∧ ¬ permitted (b + 1) b) := by
  refine ⟨by decide, ?_⟩
  unfold permitted; omega

theorem consequence (s b : Nat) :
    ((words.drop 7).take 10 = ["אמר", "רב", "כהנא", "גזירה", "שמא", "יאמרו", "מדת", "תחומין", "באה", "לכאן:"]) ∧
    (b < inferred s b ↔ ¬ permitted s b) := by
  refine ⟨by decide, ?_⟩
  unfold inferred permitted; omega

end Talmud.VisibleSurveyBeyondTheLimit
