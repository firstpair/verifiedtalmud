import VerifiedTalmud.Catalog
/-! 117b:19. Identify the cup of Grace after Meals by its position just before the fourth cup. Index a gap by the cup just completed. The absence of a successor after cup four places it outside the question. -/
namespace Talmud.TheGapBetweenTheLastTwoCups
open Catalog

def words : List String := ["מתני׳", "מזגו", "לו", "כוס", "שלישי", "מברך", "על", "מזונו", "רביעי", "גומר", "עליו", "את", "הלל", "ואומר", "עליו", "ברכת", "השיר", "בין", "הכוסות", "הללו", "אם", "רוצה", "לשתות", "ישתה", "בין", "שלישי", "לרביעי", "לא", "ישתה:"]

inductive Cup where | first | second | third | fourth deriving DecidableEq
open Cup
abbrev nextCup : Cup → Option Cup | first => some second | second => some third | third => some fourth | fourth => none
abbrev optionalDrink (c : Cup) := nextCup c ≠ none ∧ nextCup c ≠ some fourth

theorem textualCase (c : Cup) :
    ((words.drop 3).take 14 = ["כוס", "שלישי", "מברך", "על", "מזונו", "רביעי", "גומר", "עליו", "את", "הלל", "ואומר", "עליו", "ברכת", "השיר"]) ∧
    (nextCup c = some fourth ↔ c = third) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Cup) :
    ((words.drop 17).take 12 = ["בין", "הכוסות", "הללו", "אם", "רוצה", "לשתות", "ישתה", "בין", "שלישי", "לרביעי", "לא", "ישתה:"]) ∧
    (optionalDrink c ↔ c = first ∨ c = second) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheGapBetweenTheLastTwoCups
