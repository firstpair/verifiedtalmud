import VerifiedTalmud.Catalog
/-! 113a:2. Count the presumption against withholding wages and the worker’s prompt demand against one presumption against theft. This counts arguments only. Keep the single presumption favoring the worker fixed. -/
namespace Talmud.CompetingPresumptionsOnWagePayment
open Catalog

def words : List String := ["וכי", "שכיר", "עובר", "משום", "בל", "תגזול", "התם", "תרי", "חזקי", "הכא", "חדא", "חזקה", "גבי", "בעל", "הבית", "איכא", "תרי", "חזקי", "חדא", "דאין", "בעל", "הבית", "עובר", "משום", "(ויקרא", "יט,", "יג)", "בל", "תלין", "וחדא", "דאין", "שכיר", "משהא", "שכרו", "והכא", "חדא", "חזקה:"]

abbrev employerSupport (timely prompt : Bool) := (if timely then 1 else 0) + (if prompt then 1 else 0)

theorem textualCase  :
    ((words.drop 12).take 6 = ["גבי", "בעל", "הבית", "איכא", "תרי", "חזקי"] ∧
     (words.drop 19).take 5 = ["דאין", "בעל", "הבית", "עובר", "משום"] ∧
     (words.drop 30).take 7 = ["דאין", "שכיר", "משהא", "שכרו", "והכא", "חדא", "חזקה:"]) ∧
    (employerSupport true true = 1 + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t p : Bool) :
    ((words.drop 6).take 6 = ["התם", "תרי", "חזקי", "הכא", "חדא", "חזקה"]) ∧
    (1 < employerSupport t p ↔ t = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.CompetingPresumptionsOnWagePayment
