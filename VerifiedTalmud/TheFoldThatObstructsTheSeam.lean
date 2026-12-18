import VerifiedTalmud.Catalog
import VerifiedTalmud.WhyTheTwoStitchesAreRepeated
/-! 105b:1. The question at 105a:15 follows sewing and asks how one tears in order to sew two stitches. In the explanation a fold obstructs the seam and is tucked under it. Assume that the fold is present and the tear allows tucking. Apply the two-stitch minimum from the preceding question to this example alone. -/
namespace Talmud.TheFoldThatObstructsTheSeam
open Catalog

def words : List String := ["דעבדה", "כי", "כיסתא:"]

abbrev repair1726 (fold tuck : Bool) (stitches : Nat) := fold && tuck && decide (2 ≤ stitches)

theorem textualCase  :
    ((words.drop 0).take 3 = ["דעבדה", "כי", "כיסתא:"]) ∧
    (Talmud.WhyTheTwoStitchesAreRepeated.leadsTo .sewing = some .tearingToSew ∧ repair1726 true true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 0).take 3 = ["דעבדה", "כי", "כיסתא:"]) ∧
    (repair1726 true true n = false ↔ n = 0 ∨ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [repair1726]
  omega

end Talmud.TheFoldThatObstructsTheSeam
