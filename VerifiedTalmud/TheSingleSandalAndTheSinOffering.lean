import VerifiedTalmud.Catalog
/-! 60a:7. Separate the independent studded-sandal clause from the single-sandal condition. Unlisted cases are left open. The coordinates are permission and liability for the offering. Restrict the comparison to the two sandal clauses. -/
namespace Talmud.TheSingleSandalAndTheSinOffering
open Catalog

def words : List String := ["מתני׳", "לא", "יצא", "האיש", "בסנדל", "המסומר", "ולא", "ביחיד", "בזמן", "שאין", "ברגלו", "מכה", "ולא", "בתפילין", "ולא", "בקמיע", "בזמן", "שאינו", "מן", "המומחה", "ולא", "בשריון", "ולא", "בקסדא", "ולא", "במגפיים", "ואם", "יצא", "אינו", "חייב", "חטאת:"]

abbrev barred (studded single wound : Bool) := studded || (single && !wound)
abbrev ruling (s i w : Bool) := if barred s i w then some (false,false) else none

theorem textualCase (s i : Bool) :
    ((words.drop 1).take 11 = ["לא", "יצא", "האיש", "בסנדל", "המסומר", "ולא", "ביחיד", "בזמן", "שאין", "ברגלו", "מכה"]) ∧
    (barred s i false ≠ barred s i true ↔ s = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (s i w : Bool) :
    ((words.drop 26).take 5 = ["ואם", "יצא", "אינו", "חייב", "חטאת:"]) ∧
    (ruling s i w = some (false,false) ↔ barred s i w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> cases w <;> decide

end Talmud.TheSingleSandalAndTheSinOffering
