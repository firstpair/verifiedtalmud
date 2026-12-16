import VerifiedTalmud.Catalog
/-! 17b:13. Within its stated scope the permission extends to the Festival exceptions when a prior haircut was impossible. This models only the permission supplied by this clause. The following reconciliation attributed to Rav Sheila supplies the succession condition. This comparison leaves other grounds of permission open. -/
namespace Talmud.TheBaraitaOnHaircutsInMourning
open Catalog

def words : List String := ["תנו", "רבנן", "כל", "אלו", "שאמרו", "מותרין", "לגלח", "במועד", "מותרין", "לגלח", "בימי", "אבלן"]

abbrev transfer733 (listed prevented : Bool) := listed && prevented

theorem textualCase (p : Bool) :
    ((words.drop 2).take 10 = ["כל", "אלו", "שאמרו", "מותרין", "לגלח", "במועד", "מותרין", "לגלח", "בימי", "אבלן"]) ∧
    (transfer733 true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l p s : Bool) :
    ((words.drop 8).take 4 = ["מותרין", "לגלח", "בימי", "אבלן"]) ∧
    ((transfer733 l p && s) ≠ transfer733 l p ↔ l = true ∧ p = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> cases s <;> decide

end Talmud.TheBaraitaOnHaircutsInMourning
