import VerifiedTalmud.Catalog
/-! 22a:14. Represent the proposed case of collection from inferior land. Whether it challenges an interest-only rule still depends on the loan. The objection takes the mishna to allow collection without accruing interest. This contradicts necessity of interest within the proposed case, before the reply. -/
namespace Talmud.TheOrphansAndTheInterestException
open Catalog

def words : List String := ["ת\"ש", "אין", "נפרעין", "מנכסי", "יתומים", "אלא", "מן", "הזיבורית", "במאי", "עסקינן", "אילימא", "בבעל", "חוב", "עובד", "כוכבים", "מי", "צאית", "אלא", "פשיטא", "בבעל", "חוב", "ישראל", "אי", "אכיל", "ריביתא", "מי", "שבקינן", "ליה", "אלא", "דלא", "אכיל", "ריביתא", "וקתני", "נזקקין"]

abbrev objection455 (collects interest : Bool) := collects && !interest

theorem textualCase (i : Bool) :
    ((words.drop 1).take 7 = ["אין", "נפרעין", "מנכסי", "יתומים", "אלא", "מן", "הזיבורית"]) ∧
    (objection455 true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c i : Bool) :
    ((words.drop 28).take 6 = ["אלא", "דלא", "אכיל", "ריביתא", "וקתני", "נזקקין"]) ∧
    (objection455 c i = true ↔ ¬ (c = true → i = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.TheOrphansAndTheInterestException
