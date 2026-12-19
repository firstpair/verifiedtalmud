import VerifiedTalmud.Catalog
/-! 34a:16. The flag says whether consecrated. Forever forbidden. -/
namespace Talmud.ConsecratedAshesForbidden
open Catalog

def words : List String := ["ונשרפין", "דהקדש", "אפרן", "מותר", "והא", "תניא", "כל", "הנשרפין", "אפרם", "מותר", "חוץ", "מאפר", "אשירה", "ואפר", "דהקדש", "לעולם", "אסור"]

abbrev permitted3710 (consecrated : Bool) : Bool := !consecrated

theorem textualCase  :
    ((words.drop 6).take 7 = ["כל", "הנשרפין", "אפרם", "מותר", "חוץ", "מאפר", "אשירה"]) ∧
    (permitted3710 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["ואפר", "דהקדש", "לעולם", "אסור"]) ∧
    (permitted3710 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedAshesForbidden
