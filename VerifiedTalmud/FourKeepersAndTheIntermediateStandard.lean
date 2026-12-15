import VerifiedTalmud.Catalog
/-! 45a:9–11. Consider only reimbursement of the ox’s value. Superior guarding suffices for all four and complete neglect for none. Represent the borrower, paid keeper and renter by the common non-unpaid branch. -/
namespace Talmud.FourKeepersAndTheIntermediateStandard
open Catalog

def paragraph9 : List String := ["מסרו", "לשומר", "חנם", "ולשואל", "כו':", "תנו", "רבנן", "ארבעה", "נכנסו", "תחת", "הבעלים", "ואלו", "הן", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר", "הרגו", "תמין", "נהרגין", "ופטורין", "מן", "הכופר", "מועדין", "נהרגין", "ומשלמין", "את", "הכופר", "וחייבין", "להחזיר", "דמי", "שור", "לבעליו", "חוץ", "משומר", "חנם"]
def paragraph10 : List String := ["אמרי", "היכי", "דמי", "אי", "דנטריה", "אפילו", "כולהו", "נמי", "ליפטרו", "ואי", "דלא", "נטריה", "אפילו", "שומר", "חנם", "ניחייב"]
def paragraph11 : List String := ["אמרי", "הכא", "במאי", "עסקינן", "דנטריה", "שמירה", "פחותה", "ולא", "נטריה", "שמירה", "מעולה", "שומר", "חנם", "כלתה", "לו", "שמירתו", "הנך", "לא", "כלתה", "שמירתן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev owesOwner (unpaid basic superior : Bool) := !(superior || (basic && unpaid))

theorem textualCase (u : Bool) :
    ((words.drop 41).take 13 = ["אי", "דנטריה", "אפילו", "כולהו", "נמי", "ליפטרו", "ואי", "דלא", "נטריה", "אפילו", "שומר", "חנם", "ניחייב"]) ∧
    (owesOwner u true true = false ∧ owesOwner u false false = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (b s : Bool) :
    ((words.drop 58).take 7 = ["דנטריה", "שמירה", "פחותה", "ולא", "נטריה", "שמירה", "מעולה"] ∧
     (words.drop 65).take 9 = ["שומר", "חנם", "כלתה", "לו", "שמירתו", "הנך", "לא", "כלתה", "שמירתן"]) ∧
    ((owesOwner true b s ≠ owesOwner false b s) ↔ b = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.FourKeepersAndTheIntermediateStandard
