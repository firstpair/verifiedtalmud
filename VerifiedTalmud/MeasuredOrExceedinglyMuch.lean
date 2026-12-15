import VerifiedTalmud.Catalog
/-! 150a:1. Hold the request for a large amount fixed. The first reading calls for measuring it and the second for bringing it without measure. Compare just the two alternatives preserved here. -/
namespace Talmud.MeasuredOrExceedinglyMuch
open Catalog

def words : List String := ["מדוד", "והבא", "ואיכא", "דאמרי", "שאמרה", "מאד", "מאד", "הביא", "בלא", "מדה"]

abbrev fits (first measured : Bool) := first == measured

theorem textualCase (m : Bool) :
    ((words.drop 0).take 2 = ["מדוד", "והבא"] ∧
     (words.drop 5).take 5 = ["מאד", "מאד", "הביא", "בלא", "מדה"]) ∧
    (fits true m ≠ fits false m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    ((words.drop 2).take 8 = ["ואיכא", "דאמרי", "שאמרה", "מאד", "מאד", "הביא", "בלא", "מדה"]) ∧
    (fits f false = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MeasuredOrExceedinglyMuch
