import VerifiedTalmud.Catalog
/-! 99b:7. Compare a single share available to either claimant with one share issued only to both together. Consider two visits with just one claimant present each time, in either order. -/
namespace Talmud.OneShareAndJointAppearance
open Catalog

def words : List String := ["כהנת", "שנתערב", "וכו':", "חלק", "אחד", "פשיטא", "אימא", "חלק", "כאחד"]

abbrev shareCount (joint a b : Bool) : Nat := if (if joint then a && b else a || b) then 1 else 0

theorem textualCase (a b : Bool) :
    ((words.drop 3).take 6 = ["חלק", "אחד", "פשיטא", "אימא", "חלק", "כאחד"]) ∧
    (shareCount true a b ≠ shareCount false a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 6).take 3 = ["אימא", "חלק", "כאחד"]) ∧
    (shareCount true a (!a) + shareCount true (!a) a = 0) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OneShareAndJointAppearance
