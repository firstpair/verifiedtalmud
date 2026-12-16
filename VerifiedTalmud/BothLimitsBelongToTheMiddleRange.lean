import VerifiedTalmud.Catalog
/-! 55a:6. Five goes with the higher range and ten with the lower one. Both thus fall in the middle range for the rope measurement. Use inclusive endpoints and count offsets starting at zero. Six integer lengths meet the test. -/
namespace Talmud.BothLimitsBelongToTheMiddleRange
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "עלה", "דההיא", "חמשה", "כלמעלה", "עשרה", "כלמטה:"]

abbrev middle111 (length : Nat) := 5 ≤ length ∧ length ≤ 10

theorem textualCase  :
    ((words.drop 5).take 4 = ["חמשה", "כלמעלה", "עשרה", "כלמטה:"]) ∧
    (middle111 5 ∧ middle111 10 ∧ ¬ middle111 4 ∧ ¬ middle111 11) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    ((words.drop 5).take 2 = ["חמשה", "כלמעלה"] ∧
     (words.drop 7).take 2 = ["עשרה", "כלמטה:"]) ∧
    (middle111 (5 + k) ↔ k < 6) := by
  refine ⟨by decide, ?_⟩
  unfold middle111
  omega

end Talmud.BothLimitsBelongToTheMiddleRange
