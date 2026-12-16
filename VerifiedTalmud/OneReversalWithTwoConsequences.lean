import VerifiedTalmud.Catalog
/-! 33a:17. The monetary formulation describes one reversal from the perspectives of two opposing litigants. In this test the favored party is the person previously held liable. The continuation on 33b excludes reopening to convict. Acquittal does not impose a corresponding liability on a second litigant. -/
namespace Talmud.OneReversalWithTwoConsequences
open Catalog

def words : List String := ["חדא", "קתני", "דיני", "ממונות", "מחזירין", "לזכות", "שהיא", "חובה", "דכוותה", "גבי", "נפשות", "מחזירין", "לזכות"]

abbrev review811 (civil favorsAccused : Bool) := civil || favorsAccused
abbrev otherLoss811 (civil favorsAccused : Bool) := civil && favorsAccused

theorem textualCase (c : Bool) :
    ((words.drop 0).take 8 = ["חדא", "קתני", "דיני", "ממונות", "מחזירין", "לזכות", "שהיא", "חובה"]) ∧
    (otherLoss811 c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    ((words.drop 8).take 5 = ["דכוותה", "גבי", "נפשות", "מחזירין", "לזכות"]) ∧
    ((review811 false f = true ∧ otherLoss811 false f = false) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OneReversalWithTwoConsequences
