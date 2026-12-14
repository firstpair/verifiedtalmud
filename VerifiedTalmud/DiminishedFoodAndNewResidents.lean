import VerifiedTalmud.Catalog
/-! 80b:5. The result counts steps: 1 for adding food and granting it, 2 when the residents must also be told. The flags mark diminished food and new participants. He adds and grants, and must inform them, whether or not the food diminished. -/
namespace Talmud.DiminishedFoodAndNewResidents
open Catalog

def words : List String := ["מתני׳", "נתמעט", "האוכל", "מוסיף", "ומזכה", "ואין", "צריך", "להודיע", "נתוספו", "עליהן", "מוסיף", "ומזכה", "וצריך", "להודיע"]

abbrev actionNeeded (foodShort morePeople : Bool) : Nat := (if foodShort || morePeople then 1 else 0) + (if morePeople then 1 else 0)

theorem textualCase  :
    ((words.drop 1).take 7 = ["נתמעט", "האוכל", "מוסיף", "ומזכה", "ואין", "צריך", "להודיע"]) ∧
    (actionNeeded true false = 1 ∧ actionNeeded false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 8).take 6 = ["נתוספו", "עליהן", "מוסיף", "ומזכה", "וצריך", "להודיע"]) ∧
    (actionNeeded f true = 2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DiminishedFoodAndNewResidents
