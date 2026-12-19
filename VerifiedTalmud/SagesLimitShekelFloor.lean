import VerifiedTalmud.Catalog
/-! 10b:33. They restrict the proof to an assessment according to means. A proposed payment below one shekel then falls short. Here the second flag means the minimum is already met. Outside the stated case the verse supplies no such test. The continuation is 11a:1. -/
namespace Talmud.SagesLimitShekelFloor
open Catalog

def words : List String := ["ורבנן", "ההוא"]

def context11ap1 : List String := ["בהשג", "יד", "כתיב"]
def floorFromVerse (affordability alreadyOneShekel : Bool) : Bool := affordability && !alreadyOneShekel

theorem textualCase  :
    ((words.drop 0).take 2 = ["ורבנן", "ההוא"]) ∧
    ((context11ap1.drop 0).take 3 = ["בהשג", "יד", "כתיב"] ∧ (floorFromVerse true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (affordability alreadyOneShekel : Bool) :
    ((words.drop 0).take 2 = ["ורבנן", "ההוא"]) ∧
    ((context11ap1.drop 0).take 3 = ["בהשג", "יד", "כתיב"] ∧ (floorFromVerse affordability alreadyOneShekel = true ↔ affordability = true ∧ alreadyOneShekel = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases affordability <;> cases alreadyOneShekel <;> decide

end Talmud.SagesLimitShekelFloor
