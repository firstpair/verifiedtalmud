import VerifiedTalmud.Catalog
/-! 10a:1. The flag says whether Jerusalem. No release. -/
namespace Talmud.JerusalemSanctityPermanent
open Catalog

def words : List String := ["יש", "אחריה", "היתר", "וקדושת", "ירושלים", "אין", "אחריה", "היתר:"]

abbrev permanent4212 (jerusalem : Bool) : Bool := jerusalem

theorem textualCase  :
    ((words.drop 0).take 3 = ["יש", "אחריה", "היתר"]) ∧
    (permanent4212 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["וקדושת", "ירושלים", "אין", "אחריה", "היתר:"]) ∧
    (permanent4212 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JerusalemSanctityPermanent
