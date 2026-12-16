import VerifiedTalmud.Catalog
/-! 71a:20. Index the middle homeowner by zero and the two neighbors by one and two. The stated exemption concerns each neighbor with the homeowner. For the arrangement under discussion each side can pair with the middle without a further eruv, but the two outer sides still require one together. -/
namespace Talmud.NeighborsAndTheMiddleCourtyard
open Catalog

def words : List String := ["מאי", "אין", "צריכין", "לערב", "שכנים", "בהדי", "בעל", "הבית", "אבל", "שכנים", "בהדי", "הדדי", "צריכין", "לערב"]

abbrev needs123 (a b : Nat) := a ≠ b ∧ a ≠ 0 ∧ b ≠ 0

theorem textualCase (n : Nat) :
    ((words.drop 1).take 7 = ["אין", "צריכין", "לערב", "שכנים", "בהדי", "בעל", "הבית"]) ∧
    (¬ needs123 n 0 ∧ ¬ needs123 0 n) := by
  refine ⟨by decide, ?_⟩
  unfold needs123
  omega

theorem consequence  :
    ((words.drop 8).take 6 = ["אבל", "שכנים", "בהדי", "הדדי", "צריכין", "לערב"]) ∧
    (¬ needs123 1 0 ∧ ¬ needs123 0 2 ∧ needs123 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeighborsAndTheMiddleCourtyard
