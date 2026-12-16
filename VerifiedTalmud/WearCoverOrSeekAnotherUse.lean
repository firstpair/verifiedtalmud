import VerifiedTalmud.Catalog
/-! 14b:13. A sewn garment can be worn and unsewn material can serve as a covering. None records the unanswered question about mixed fabric here. It does not exclude a use established later. -/
namespace Talmud.WearCoverOrSeekAnotherUse
open Catalog

def words : List String := ["גמ׳", "בשלמא", "תפורין", "חזו", "למלבוש", "שאין", "תפורין", "נמי", "חזו", "לכסויי", "אלא", "כלאים", "למאי", "חזו"]

abbrev uses550 (mixed sewn : Bool) := if mixed then none else if sewn then some "wear" else some "cover"

theorem textualCase (s : Bool) :
    ((words.drop 1).take 9 = ["בשלמא", "תפורין", "חזו", "למלבוש", "שאין", "תפורין", "נמי", "חזו", "לכסויי"]) ∧
    ((uses550 false s).isSome = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m s : Bool) :
    ((words.drop 10).take 4 = ["אלא", "כלאים", "למאי", "חזו"]) ∧
    (uses550 m s = none ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.WearCoverOrSeekAnotherUse
