import VerifiedTalmud.Catalog
/-! 9b:13. One who plants, sinks a branch or grafts on the eve of the Sabbatical Year thirty days before Rosh HaShana gains a year and may keep the plant in the Sabbatical Year. No year is counted, and he may not keep the plant in the Sabbatical Year. -/
namespace Talmud.PlantingThirtyDaysBeforeTheSeventhYear
open Catalog

def words : List String := ["ת\"ר", "אחד", "הנוטע", "אחד", "המבריך", "ואחד", "המרכיב", "ערב", "שביעית", "שלשים", "יום", "לפני", "ראש", "השנה", "עלתה", "לו", "שנה", "ומותר", "לקיימן", "בשביעית", "פחות", "משלשים", "יום", "לפני", "ראש", "השנה", "לא", "עלתה", "לו", "שנה", "ואסור", "לקיימן", "בשביעית"]

abbrev countsAsYear (daysBeforeNewYear : Nat) : Bool := 30 ≤ daysBeforeNewYear

theorem textualCase  :
    ((words.drop 9).take 8 = ["שלשים", "יום", "לפני", "ראש", "השנה", "עלתה", "לו", "שנה"]) ∧
    (countsAsYear 30 = true ∧ countsAsYear 45 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 10 = ["פחות", "משלשים", "יום", "לפני", "ראש", "השנה", "לא", "עלתה", "לו", "שנה"]) ∧
    (countsAsYear 29 = false ∧ countsAsYear 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlantingThirtyDaysBeforeTheSeventhYear
