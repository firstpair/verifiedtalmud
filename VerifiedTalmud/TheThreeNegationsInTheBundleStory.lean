import VerifiedTalmud.Catalog
/-! 82a:1. Represent only the three actions denied in the story. Even with no eating, the first two conditions remain independent. Fix the first two exclusions and model the bundle’s state when the vegetable is taken and eaten. This records the narrative without assuming its explanation of danger. -/
namespace Talmud.TheThreeNegationsInTheBundleStory
open Catalog

def words : List String := ["דלא", "מקנח", "לכו", "בחספא", "ולא", "קטיל", "לכו", "כינא", "אמנייכו", "ולא", "שליף", "לכו", "ירקא", "ואכיל", "לכו", "מכישא", "דאסיר", "גינאה:"]

abbrev avoided248 (shard lice bound ate : Bool) := !(shard || lice || (bound && ate))

theorem textualCase (s l : Bool) :
    ((words.drop 0).take 9 = ["דלא", "מקנח", "לכו", "בחספא", "ולא", "קטיל", "לכו", "כינא", "אמנייכו"]) ∧
    (avoided248 s l true false = true ↔ s = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (b a : Bool) :
    ((words.drop 9).take 9 = ["ולא", "שליף", "לכו", "ירקא", "ואכיל", "לכו", "מכישא", "דאסיר", "גינאה:"]) ∧
    (avoided248 false false b a = false ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.TheThreeNegationsInTheBundleStory
