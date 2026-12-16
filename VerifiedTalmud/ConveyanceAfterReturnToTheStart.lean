import VerifiedTalmud.Catalog
/-! 15b:1. Read the last word of the argument begun on 15a. Under the view requiring renewed conveyance, a priest must perform the second act after the blood returns to its starting point. Restrict the model to the requirement that every necessary conveyance be performed by a priest. Changing the second bearer matters exactly when the first act qualified and a new act was needed. -/
namespace Talmud.ConveyanceAfterReturnToTheStart
open Catalog

def words : List String := ["לאמטוייה"]

abbrev qualifies344 (firstPriest returned secondPriest : Bool) := firstPriest && (!returned || secondPriest)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 1 = ["לאמטוייה"]) ∧
    (qualifies344 true true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p r : Bool) :
    ((words.drop 0).take 1 = ["לאמטוייה"]) ∧
    (qualifies344 p r true ≠ qualifies344 p r false ↔ p = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.ConveyanceAfterReturnToTheStart
