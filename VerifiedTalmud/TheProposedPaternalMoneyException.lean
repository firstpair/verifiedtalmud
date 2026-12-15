import VerifiedTalmud.Catalog
import VerifiedTalmud.OwnershipAndTheParticularSin
/-! 27b:8. Use the continuation at 28a to restrict the nazirite analogy to unallocated funds. The proposal concerns using that analogy for a regular sin offering. Import the answer at 28a. Even a matching sin cannot overcome lack of ownership in this test for regular offerings. -/
namespace Talmud.TheProposedPaternalMoneyException
open Catalog

def words : List String := ["יכול", "לא", "יצא", "בקרבן", "אביו", "בבהמה", "שהפריש", "אפי'", "מן", "הקלה", "על", "הקלה", "מן", "החמורה", "על", "החמורה", "שהרי", "אין", "אדם", "מגלח", "על", "בהמת", "אביו", "בנזירות", "אבל", "יוצא", "במעות", "שהפריש", "אביו", "אפי'", "מן", "החמורה", "על", "הקלה", "או", "מן", "הקלה", "על", "החמורה", "שהרי", "אדם", "מגלח", "על", "מעות", "אביו", "בנזירות"]

abbrev finalTest := Talmud.OwnershipAndTheParticularSin.matchesOffering
abbrev proposed (money unallocated : Bool) := money && unallocated

theorem textualCase (u : Bool) :
    ((words.drop 16).take 8 = ["שהרי", "אין", "אדם", "מגלח", "על", "בהמת", "אביו", "בנזירות"] ∧
     (words.drop 39).take 7 = ["שהרי", "אדם", "מגלח", "על", "מעות", "אביו", "בנזירות"]) ∧
    (proposed true u ≠ proposed false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 5 = ["יכול", "לא", "יצא", "בקרבן", "אביו"] ∧
     (words.drop 24).take 5 = ["אבל", "יוצא", "במעות", "שהפריש", "אביו"]) ∧
    (finalTest false s = false ∧ proposed true true ≠ finalTest false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheProposedPaternalMoneyException
