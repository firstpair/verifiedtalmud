import VerifiedTalmud.Catalog
/-! 81b:1. The second flag says whether the offering is from tithe. Both from tithe. -/
namespace Talmud.ThanksOfferingFromTitheMoney
open Catalog

def words : List String := ["תודה", "עלי", "מן", "החולין", "ולחמה", "מן", "המעשר", "יביא", "היא", "ולחמה", "מן", "החולין", "תודה", "מן", "המעשר", "ולחמה", "מן", "החולין", "יביא", "היא", "ולחמה", "מן", "המעשר", "יביא", "ולא", "יביא", "מחיטי", "מעשר", "שני", "אלא", "ממעות", "מעשר", "שני:"]

abbrev titheMoney3185 (loavesFromTithe offeringFromTithe : Bool) : Bool := offeringFromTithe

theorem textualCase  :
    ((words.drop 0).take 12 = ["תודה", "עלי", "מן", "החולין", "ולחמה", "מן", "המעשר", "יביא", "היא", "ולחמה", "מן", "החולין"]) ∧
    (titheMoney3185 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 11 = ["תודה", "מן", "המעשר", "ולחמה", "מן", "החולין", "יביא", "היא", "ולחמה", "מן", "המעשר"]) ∧
    (titheMoney3185 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksOfferingFromTitheMoney
