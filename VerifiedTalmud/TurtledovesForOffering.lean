import VerifiedTalmud.Catalog
/-! 61b:7. A true flag adopts the answer that the verse is needed for offerings. Rav Ukva bar Ḥama gives it, and his catalog identity is not settled here. Only the purpose named in the answer is modeled. -/
namespace Talmud.TurtledovesForOffering
open Catalog

def words : List String := ["אלא", "תורין", "דכתב", "רחמנא", "למה", "לי", "אמר", "רב", "עוקבא", "בר", "חמא", "לקרבן", "אמר", "רב", "נחמן"]

abbrev needed (forOffering : Bool) := forOffering

theorem textualCase (o : Bool) :
    ((words.drop 1).take 5 = ["תורין", "דכתב", "רחמנא", "למה", "לי"]) ∧
    (needed o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 11).take 1 = ["לקרבן"]) ∧
    (needed a = needed b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TurtledovesForOffering
