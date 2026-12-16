import VerifiedTalmud.Catalog
/-! 25b:4. The sapling and the obligation to wait for its fruit supply the analogy. The final words join the butchers and those who fail to observe the menstrual restriction. -/
namespace Talmud.SaplingAsRebuke
open Catalog

def words : List String := ["נטיעה", "מקטע", "רגליהון", "דקצביא", "ודבועלי", "נדות"]

abbrev rebuke528 := words.take 3
abbrev targets528 := words.drop 3

theorem textualCase  :
    ((words.drop 0).take 3 = ["נטיעה", "מקטע", "רגליהון"]) ∧
    (rebuke528 = ["נטיעה", "מקטע", "רגליהון"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["דקצביא", "ודבועלי", "נדות"]) ∧
    (targets528 = ["דקצביא", "ודבועלי", "נדות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaplingAsRebuke
