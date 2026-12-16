import VerifiedTalmud.Catalog
/-! 99b:5. The initial inference distinguishes formal allocation to an acute mourner from sharing someone else’s portion by invitation in the evening. The proposed reading differs from an allocation-only rule exactly for an invited nonrecipient. A contrary teaching follows, so the inference is provisional. -/
namespace Talmud.AnInvitationWithoutAnAllocatedShare
open Catalog

def words : List String := ["ואינו", "חולק", "לאכול", "כו':", "מיפלג", "הוא", "דלא", "פליג", "וכי", "מזמני", "ליה", "אכיל"]

abbrev access983 (allocated invited : Bool) := allocated || invited

theorem textualCase (i : Bool) :
    ((words.drop 0).take 4 = ["ואינו", "חולק", "לאכול", "כו':"] ∧
     (words.drop 4).take 4 = ["מיפלג", "הוא", "דלא", "פליג"]) ∧
    (access983 false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a i : Bool) :
    ((words.drop 8).take 4 = ["וכי", "מזמני", "ליה", "אכיל"]) ∧
    (access983 a i ≠ a ↔ a = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

end Talmud.AnInvitationWithoutAnAllocatedShare
