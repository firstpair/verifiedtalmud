import VerifiedTalmud.Catalog
/-! 22a:10. Encode the donkey and the bed as two alternatives. Test eligibility under the inability-to-walk clause alone. Within the stated case the bed is included alongside the donkey. No priority between modes is assumed. -/
namespace Talmud.TransportForTheNewMoonWitness
open Catalog

def words : List String := ["מתני׳", "מי", "שראה", "את", "החדש", "ואינו", "יכול", "להלך", "מוליכים", "אותו", "על", "החמור", "אפי'", "במטה", "ואם", "צודה", "להם", "לוקחין", "בידן", "מקלות"]

abbrev aid1585 (saw walks : Bool) := saw && !walks
abbrev modes1585 (saw walks : Bool) := if aid1585 saw walks then [true,false] else []

theorem textualCase (s w : Bool) :
    ((words.drop 1).take 13 = ["מי", "שראה", "את", "החדש", "ואינו", "יכול", "להלך", "מוליכים", "אותו", "על", "החמור", "אפי'", "במטה"]) ∧
    ((modes1585 s w).length = 2 ↔ s = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (s w : Bool) :
    ((words.drop 8).take 6 = ["מוליכים", "אותו", "על", "החמור", "אפי'", "במטה"]) ∧
    (false ∈ modes1585 s w ↔ true ∈ modes1585 s w) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.TransportForTheNewMoonWitness
