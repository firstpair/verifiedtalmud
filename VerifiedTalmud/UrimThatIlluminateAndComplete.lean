import VerifiedTalmud.Catalog
/-! 73b:3–4. The flags mark a prophet’s decree and a decree of the Urim and Tummim. A prophet’s can be retracted; one given through the Urim cannot. The flags mark that they illuminate their words and that they fulfill them; the name joins both. -/
namespace Talmud.UrimThatIlluminateAndComplete
open Catalog

def paragraph3 : List String := ["ואף", "על", "פי", "שגזירת", "נביא", "חוזרת", "גזירת", "אורים", "ותומים", "אינה", "חוזרת", "שנאמר", "(במדבר", "כז,", "כא)", "במשפט", "האורים"]
def paragraph4 : List String := ["למה", "נקרא", "שמן", "אורים", "ותומים", "אורים", "שמאירין", "את", "דבריהן", "תומים", "שמשלימין", "את", "דבריהן"]

def words : List String := paragraph3 ++ paragraph4
abbrev retractable (prophetic byUrim : Bool) : Bool := prophetic && !byUrim
abbrev fulfilled (illuminates completes : Bool) : Bool := illuminates && completes

theorem textualCase (p : Bool) :
    ((words.drop 6).take 5 = ["גזירת", "אורים", "ותומים", "אינה", "חוזרת"]) ∧
    (retractable p true = false ∧ retractable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i c : Bool) :
    ((words.drop 22).take 8 = ["אורים", "שמאירין", "את", "דבריהן", "תומים", "שמשלימין", "את", "דבריהן"]) ∧
    (fulfilled i c = true ↔ i = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.UrimThatIlluminateAndComplete
