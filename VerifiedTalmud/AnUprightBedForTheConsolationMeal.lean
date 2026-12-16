import VerifiedTalmud.Catalog
/-! 24b:12. The mishna limits these observances during the intermediate days. The test addresses the meal and holds other circumstances fixed. The additional seating requirement applies even within the close family. -/
namespace Talmud.AnUprightBedForTheConsolationMeal
open Catalog

def words : List String := ["מתני׳", "אין", "קורעין", "ולא", "חולצין", "ואין", "מברין", "אלא", "קרוביו", "של", "מת", "ואין", "מברין", "אלא", "על", "מטה", "זקופה:"]

abbrev meal739 (relative upright : Bool) := relative && upright

theorem textualCase (u : Bool) :
    ((words.drop 1).take 10 = ["אין", "קורעין", "ולא", "חולצין", "ואין", "מברין", "אלא", "קרוביו", "של", "מת"]) ∧
    (meal739 false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    ((words.drop 11).take 6 = ["ואין", "מברין", "אלא", "על", "מטה", "זקופה:"]) ∧
    (meal739 r true ≠ meal739 r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AnUprightBedForTheConsolationMeal
