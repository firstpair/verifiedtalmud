import VerifiedTalmud.Catalog
/-! 115a:1. Rava’s distinction on 114b concerns an owner who does not ordinarily sell his belongings. The flag concerns satisfaction of the full-detail requirement alone. If full detail is already available both meet this test. The continuation separately considers evidence that a theft occurred. -/
namespace Talmud.TheOwnerWhoRarelySells
open Catalog

def words : List String := ["לא", "צריך", "לאהדורי", "עליה", "כולי", "האי"]

abbrev burden545 (habitual complete : Bool) := !habitual || complete

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["לא", "צריך", "לאהדורי", "עליה", "כולי", "האי"]) ∧
    (burden545 false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 0).take 6 = ["לא", "צריך", "לאהדורי", "עליה", "כולי", "האי"]) ∧
    (burden545 true c ≠ burden545 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheOwnerWhoRarelySells
