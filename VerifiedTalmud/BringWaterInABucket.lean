import VerifiedTalmud.Catalog
/-! 104a:1. The flag says whether a bucket could be used. Bring water in a bucket. -/
namespace Talmud.BringWaterInABucket
open Catalog

def words : List String := ["איבעי", "לך", "לאתויי", "בדוולא"]

abbrev liable2949 (bucketPossible : Bool) : Bool := bucketPossible

theorem textualCase  :
    ((words.drop 0).take 2 = ["איבעי", "לך"]) ∧
    (liable2949 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לאתויי", "בדוולא"]) ∧
    (liable2949 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BringWaterInABucket
