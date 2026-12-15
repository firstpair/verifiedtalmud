import VerifiedTalmud.Catalog
/-! 45b:3–4. The first flag marks a claim within the payment time, the second that payment is disputed. Past the deadline there is a presumption that the employer did not delay wages, so the worker does not swear and collect. The first flag marks the presumption that the employer does not delay wages, the second that the worker would wait to be paid. There are two presumptions: the employer pays on time, and a worker does not leave his wages waiting. -/
namespace Talmud.TwoPresumptionsForTheEmployer
open Catalog

def paragraph3 : List String := ["חזקה", "אין", "בעל", "הבית", "עובר", "בבל", "תלין", "והאמרת", "בעל", "הבית", "טרוד", "בפועליו", "הוא", "הני", "מילי", "מקמי", "דלימטי", "זמן", "חיובא", "הוא", "כי", "מטי", "זמן", "חיובא", "רמי", "אנפשיה", "ומידכר"]
def paragraph4 : List String := ["וכי", "שכיר", "עובר", "משום", "(ויקרא", "יט,", "יג)", "בל", "תגזול", "גבי", "בעל", "הבית", "איכא", "תרי", "חזקי", "חדא", "דאין", "בעל", "הבית", "עובר", "(ויקרא", "יט,", "יג)", "בבל", "תלין", "וחדא", "דאין", "שכיר", "משהא", "שכרו"]

def words : List String := paragraph3 ++ paragraph4
abbrev workerSwears (withinTime disputed : Bool) : Bool := withinTime && disputed
abbrev employerBelieved (noDelay workerWaits : Bool) : Bool := noDelay || !workerWaits

theorem textualCase (d : Bool) :
    ((words.drop 0).take 7 = ["חזקה", "אין", "בעל", "הבית", "עובר", "בבל", "תלין"]) ∧
    (workerSwears false d = false ∧ workerSwears true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d w : Bool) :
    ((words.drop 39).take 3 = ["איכא", "תרי", "חזקי"]) ∧
    (employerBelieved true w = true ∧ employerBelieved d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.TwoPresumptionsForTheEmployer
