import VerifiedTalmud.Catalog
/-! 7a:10–11. Test the contested inference with the label fixed. Restricted scope defeats only this evidence. Track the scope of this list separately from the strength of the calendar evidence. -/
namespace Talmud.FirstForOnePurposeAndCountingYears
open Catalog

def paragraph10 : List String := ["וכולהו", "מאי", "טעמא", "לא", "אמרי", "מהאי", "דלמא", "מאי", "ראשון", "ראשון", "למילתיה"]
def paragraph11 : List String := ["ותנא", "דידן", "בשנים", "קמיירי", "בחדשים", "לא", "קמיירי:"]

def words : List String := paragraph10 ++ paragraph11
abbrev supportsMonths (firstLabel generalScope : Bool) := firstLabel && generalScope
abbrev listedYear (boundary years : Bool) := boundary && years

theorem textualCase (s : Bool) :
    ((words.drop 6).take 5 = ["דלמא", "מאי", "ראשון", "ראשון", "למילתיה"]) ∧
    (supportsMonths true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 13).take 5 = ["בשנים", "קמיירי", "בחדשים", "לא", "קמיירי:"]) ∧
    (listedYear (supportsMonths true s) false = false ∧ listedYear (supportsMonths true s) true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FirstForOnePurposeAndCountingYears
