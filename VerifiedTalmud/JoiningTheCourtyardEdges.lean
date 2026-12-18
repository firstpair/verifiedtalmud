import VerifiedTalmud.Catalog
/-! 9b:11. Test the proposed attachment on both sides, in whole handbreadths. The one-cubit difference in 9b:12 supplies six handbreadths, so at least one gap reaches the cutoff. Hold the left gap fixed and reduce a positive right gap by one. In the two-and-four arrangement of 9b:13 even a reduction to three leaves that edge open. -/
namespace Talmud.JoiningTheCourtyardEdges
open Catalog

def words : List String := ["ולימא", "לבוד", "ותשתרי"]

abbrev joined2136 (left right : Nat) := left < 3 ∧ right < 3

theorem textualCase (l r : Nat) :
    ((words.drop 0).take 3 = ["ולימא", "לבוד", "ותשתרי"]) ∧
    (l + r = 6 → ¬ joined2136 l r) := by
  refine ⟨by decide, ?_⟩
  unfold joined2136
  omega

theorem consequence (l r : Nat) :
    ((words.drop 0).take 3 = ["ולימא", "לבוד", "ותשתרי"]) ∧
    ((¬ joined2136 l r ∧ joined2136 l (r-1)) ↔ l < 3 ∧ r = 3) := by
  refine ⟨by decide, ?_⟩
  unfold joined2136
  omega

end Talmud.JoiningTheCourtyardEdges
