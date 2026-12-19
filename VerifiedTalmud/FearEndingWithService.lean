import VerifiedTalmud.Catalog
/-! 28a:10–13. Model only the argumentative alternatives offered for the injury in the baraita. A risk of loss could explain the exemption even if a general authorization were rejected. The reply takes removal of fear at the end of service as the change. Holding propensity fixed, earlier restraint is compatible with either future outcome. -/
namespace Talmud.FearEndingWithService
open Catalog

def paragraph10 : List String := ["ת\"ש", "מניין", "לנרצע", "שכלו", "לו", "ימיו", "ורבו", "מסרהב", "בו", "לצאת", "וחבל", "ועשה", "בו", "חבורה", "שהוא", "פטור"]
def paragraph11 : List String := ["ת\"ל", "(במדבר", "לה,", "לב)", "לא", "תקחו", "כופר", "לשוב", "לא", "תקחו", "כופר", "לשב"]
def paragraph12 : List String := ["הכא", "במאי", "עסקינן", "בעבדא", "גנבא"]
def paragraph13 : List String := ["עד", "האידנא", "לא", "גנב", "והשתא", "גנב", "עד", "האידנא", "הוה", "אימתיה", "דרביה", "עליה", "השתא", "לית", "ליה", "אימתא", "דרביה", "עליה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def risk (wouldSteal constrained : Bool) := wouldSteal && !constrained
def explains (general danger : Bool) := general || danger

theorem textualCase (general : Bool) :
    ((words.drop 2).take 4 = ["לנרצע", "שכלו", "לו", "ימיו"] ∧
     (words.drop 10).take 6 = ["וחבל", "ועשה", "בו", "חבורה", "שהוא", "פטור"] ∧
     (words.drop 24).take 4 = ["לא", "תקחו", "כופר", "לשב"] ∧
     (words.drop 31).take 2 = ["בעבדא", "גנבא"]) ∧
    (explains general true = true ∧ (explains general false = true ↔ general = true)) := by
  refine ⟨by decide, ?_⟩
  cases general <;> decide

theorem consequence (propensity : Bool) :
    ((words.drop 33).take 6 = ["עד", "האידנא", "לא", "גנב", "והשתא", "גנב"] ∧
     (words.drop 41).take 10 = ["הוה", "אימתיה", "דרביה", "עליה", "השתא", "לית", "ליה", "אימתא", "דרביה", "עליה"]) ∧
    (risk propensity true = false ∧ (risk propensity false ≠ risk propensity true ↔ propensity = true)) := by
  refine ⟨by decide, ?_⟩
  cases propensity <;> decide

end Talmud.FearEndingWithService
