import VerifiedTalmud.Catalog
/-! 45b:2. Not indispensable. Neither. -/
namespace Talmud.OfferingsDoNotHoldBackBread
open Catalog

def words : List String := ["מתני׳", "הפר", "והאילים", "והכבשים", "והשעיר", "אין", "מעכבין", "את", "הלחם", "ולא", "הלחם", "מעכבן"]

abbrev indispensable4601 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 8 = ["הפר", "והאילים", "והכבשים", "והשעיר", "אין", "מעכבין", "את", "הלחם"]) ∧
    (indispensable4601 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["ולא", "הלחם", "מעכבן"]) ∧
    (indispensable4601 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfferingsDoNotHoldBackBread
