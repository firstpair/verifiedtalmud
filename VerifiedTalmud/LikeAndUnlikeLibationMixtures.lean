import VerifiedTalmud.Catalog
/-! 73a:2. Use arbitrary discrete units of the forbidden component. Hold the rules of this mishna fixed. Use one unit for the comparison and a separate flag for detectable taste in either direction. -/
namespace Talmud.LikeAndUnlikeLibationMixtures
open Catalog

def words : List String := ["מתני׳", "יין", "נסך", "אסור", "ואוסר", "בכל", "שהוא", "יין", "ביין", "ומים", "במים", "בכל", "שהוא", "יין", "במים", "ומים", "ביין", "בנותן", "טעם"]

abbrev prohibitedMix (same taste : Bool) (amount : Nat) : Prop := 0 < amount ∧ (same = true ∨ taste = true)

theorem textualCase (n : Nat) :
    ((words.drop 7).take 6 = ["יין", "ביין", "ומים", "במים", "בכל", "שהוא"]) ∧
    (prohibitedMix true false n ↔ n ≠ 0) := by
  refine ⟨by decide, ?_⟩
  simp [prohibitedMix] <;> omega

theorem consequence (t : Bool) :
    ((words.drop 13).take 6 = ["יין", "במים", "ומים", "ביין", "בנותן", "טעם"]) ∧
    ((prohibitedMix true t 1 ∧ ¬ prohibitedMix false t 1 ↔ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LikeAndUnlikeLibationMixtures
