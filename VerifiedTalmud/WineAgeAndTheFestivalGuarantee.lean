import VerifiedTalmud.Catalog
/-! 98a:1. Use a year index at least three and the specified one-year and three-year offsets. This compares vintage years rather than days elapsed. Separate the Shavuot durability guarantee from the vintage calculation. Only the latter is used to compare the two sale dates. -/
namespace Talmud.WineAgeAndTheFestivalGuarantee
open Catalog

def words : List String := ["מבושם", "אני", "מוכר", "לך", "חייב", "להעמיד", "לו", "עד", "העצרת", "וישן", "משל", "אשתקד", "ומיושן", "משל", "ג'", "שנים:"]

abbrev vintage74 (sale age : Nat) := sale - age

theorem textualCase (y : Nat) :
    ((words.drop 9).take 7 = ["וישן", "משל", "אשתקד", "ומיושן", "משל", "ג'", "שנים:"]) ∧
    (3 ≤ y → vintage74 y 3 + 2 = vintage74 y 1) := by
  refine ⟨by decide, ?_⟩
  unfold vintage74
  omega

theorem consequence (x y : Nat) :
    ((words.drop 0).take 9 = ["מבושם", "אני", "מוכר", "לך", "חייב", "להעמיד", "לו", "עד", "העצרת"] ∧
     (words.drop 9).take 7 = ["וישן", "משל", "אשתקד", "ומיושן", "משל", "ג'", "שנים:"]) ∧
    (1 ≤ x → 3 ≤ y → (vintage74 x 1 = vintage74 y 3 ↔ y = x + 2)) := by
  refine ⟨by decide, ?_⟩
  unfold vintage74
  omega

end Talmud.WineAgeAndTheFestivalGuarantee
