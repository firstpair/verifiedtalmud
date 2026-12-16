import VerifiedTalmud.Catalog
/-! 34b:9. Restrict to collecting from orphans’ property and to the oath requirement in the question. Without an exception the claimant’s status makes no difference. The continuation on 35a considers a special leniency to facilitate remarriage and rejects it. Such an exception would affect precisely an unsworn widow. -/
namespace Talmud.TheWidowAndTheGeneralOathRequirement
open Catalog

def words : List String := ["גמ׳", "מאי", "איריא", "אלמנה", "אפילו", "כולי", "עלמא", "נמי", "דהא", "קיימא", "לן", "הבא", "ליפרע", "מנכסי", "יתומין", "לא", "יפרע", "אלא", "בשבועה", "אלמנה", "אצטריכא", "ליה", "סד\"א"]

abbrev passes170 (widow sworn exception : Bool) := sworn || (widow && exception)

theorem textualCase (w s : Bool) :
    ((words.drop 11).take 8 = ["הבא", "ליפרע", "מנכסי", "יתומין", "לא", "יפרע", "אלא", "בשבועה"]) ∧
    (passes170 w s false = passes170 (!w) s false ∧ passes170 w s false = s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    ((words.drop 19).take 4 = ["אלמנה", "אצטריכא", "ליה", "סד\"א"]) ∧
    (passes170 w s true ≠ passes170 w s false ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheWidowAndTheGeneralOathRequirement
