import VerifiedTalmud.Catalog
/-! 72b:1–2. Restrict the comparison to the schedule in this report, without resolving the dispute. The delayed case remains a Torah obligation even in the view that permits nighttime. Exhibit the three conditions together. -/
namespace Talmud.TimingDoesNotDetermineTheSourceOfDuty
open Catalog

def paragraph1 : List String := ["אין", "נימולין", "אלא", "ביום", "שלא", "בזמנו", "נימולין", "ביום", "ובלילה", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "משוך", "דאורייתא", "ומר", "סבר", "משוך", "דרבנן"]
def paragraph2 : List String := ["ותסברא", "קטן", "שעבר", "זמנו", "מי", "איכא", "למ\"ד", "דרבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev permittedTime (delayed day : Bool) := day || delayed
abbrev sourceHypothesis (torah delayed day : Bool) := torah && permittedTime delayed day && !day

theorem textualCase (d : Bool) :
    ((words.drop 0).take 4 = ["אין", "נימולין", "אלא", "ביום"] ∧
     (words.drop 4).take 5 = ["שלא", "בזמנו", "נימולין", "ביום", "ובלילה"]) ∧
    (permittedTime true d ≠ permittedTime false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 21).take 8 = ["ותסברא", "קטן", "שעבר", "זמנו", "מי", "איכא", "למ\"ד", "דרבנן"]) ∧
    (sourceHypothesis true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TimingDoesNotDetermineTheSourceOfDuty
