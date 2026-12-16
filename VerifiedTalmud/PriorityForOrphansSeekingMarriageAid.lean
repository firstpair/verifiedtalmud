import VerifiedTalmud.Catalog
/-! 67b:1. When both orphans seek marriage assistance the girl receives priority and the boy remains next in the queue. The baraita gives anticipated humiliation as the reason for ordering the requests. The test distinguishes priority from loss of eligibility. -/
namespace Talmud.PriorityForOrphansSeekingMarriageAid
open Catalog

def words : List String := ["שבאו", "לינשא", "משיאין", "את", "היתומה", "ואחר", "כך", "משיאין", "את", "היתום", "מפני", "שבושתה", "של", "אשה", "מרובה", "משל", "איש:"]

abbrev queue657 (girl boy : Bool) := (if girl then ["girl"] else []) ++ (if boy then ["boy"] else [])

theorem textualCase  :
    ((words.drop 0).take 10 = ["שבאו", "לינשא", "משיאין", "את", "היתומה", "ואחר", "כך", "משיאין", "את", "היתום"]) ∧
    ((queue657 true true).head? = some "girl" ∧ (queue657 true true).drop 1 = ["boy"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g b : Bool) :
    ((words.drop 10).take 7 = ["מפני", "שבושתה", "של", "אשה", "מרובה", "משל", "איש:"]) ∧
    ("boy" ∈ queue657 g b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

end Talmud.PriorityForOrphansSeekingMarriageAid
