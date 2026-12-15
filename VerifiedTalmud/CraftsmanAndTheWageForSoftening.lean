import VerifiedTalmud.Catalog
/-! 99a:15. The Gemara concludes that everyone agrees a craftsman does not acquire ownership of the enhancement. The flag marks acquisition by the craftsman. They disagree whether the wage accrues from the beginning of the work to its end. The flags mark accrual throughout the work and completion. -/
namespace Talmud.CraftsmanAndTheWageForSoftening
open Catalog

def words : List String := ["לא", "דכולי", "עלמא", "אין", "אומן", "קונה", "בשבח", "כלי", "אלא", "הכא", "בישנה", "לשכירות", "מתחילה", "ועד", "סוף", "קא", "מיפלגי"]

abbrev enhancementOwner (craftsmanAcquires : Bool) (craftsman owner : String) : String := if craftsmanAcquires then craftsman else owner
abbrev wageDue (accruesThroughout finished : Bool) : Bool := accruesThroughout || finished

theorem textualCase  :
    ((words.drop 1).take 7 = ["דכולי", "עלמא", "אין", "אומן", "קונה", "בשבח", "כלי"]) ∧
    (enhancementOwner false "craftsman" "owner" = "owner") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 10).take 7 = ["בישנה", "לשכירות", "מתחילה", "ועד", "סוף", "קא", "מיפלגי"]) ∧
    (wageDue true false = true ∧ wageDue false false = false ∧ wageDue a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CraftsmanAndTheWageForSoftening
