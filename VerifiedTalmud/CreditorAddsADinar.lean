import VerifiedTalmud.Catalog
/-! 31a:1. The flag says whether the debtor consecrated it. Adds a dinar and redeems. -/
namespace Talmud.CreditorAddsADinar
open Catalog

def words : List String := ["ואתי", "מלוה", "ופריק", "דתנן", "מוסיף", "עוד", "דינר", "ופודה", "את", "הנכסים", "האלו", "כי", "פליגי", "דזבין", "מלוה", "וקדיש", "מלוה"]

abbrev redeems2971 (consecrated : Bool) : Bool := consecrated

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואתי", "מלוה", "ופריק"]) ∧
    (redeems2971 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["מוסיף", "עוד", "דינר", "ופודה", "את", "הנכסים", "האלו"]) ∧
    (redeems2971 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreditorAddsADinar
