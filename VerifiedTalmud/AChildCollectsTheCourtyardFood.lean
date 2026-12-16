import VerifiedTalmud.Catalog
/-! 49b:1. The single word continues the comparison on 49a. Shmuel requires acquisition through a competent agent. Rabba treats the food as establishing residence. Assume all other conditions hold. Only capacity for agency is varied. An adult here is otherwise qualified. -/
namespace Talmud.AChildCollectsTheCourtyardFood
open Catalog

def words : List String := ["וקטן"]

abbrev effective589 (acquisition minor : Bool) := !(acquisition && minor)

theorem textualCase (a : Bool) :
    ((words.drop 0).take 1 = ["וקטן"]) ∧
    (effective589 a true = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    ((words.drop 0).take 1 = ["וקטן"]) ∧
    (effective589 true m ≠ effective589 false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AChildCollectsTheCourtyardFood
