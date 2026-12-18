import VerifiedTalmud.Catalog
/-! 74a:8. The anonymous answer excludes a counted object for which benefit is permitted. Model the joint requirements for this list only. The second exclusion tests the converse case of an uncounted item. -/
namespace Talmud.TwoIndependentMixtureExclusions
open Catalog

def words : List String := ["הרי", "אלו:", "למעוטי", "מאי", "למעוטי", "דבר", "שבמנין", "ולאו", "איסורי", "הנאה", "א\"נ", "למעוטי", "איסורי", "הנאה", "ולא", "דבר", "שבמנין:"]

abbrev included2118 (counted forbiddenBenefit : Bool) := counted && forbiddenBenefit

theorem textualCase (c b : Bool) :
    ((words.drop 4).take 6 = ["למעוטי", "דבר", "שבמנין", "ולאו", "איסורי", "הנאה"]) ∧
    (included2118 c b ≠ c ↔ c = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (c b : Bool) :
    ((words.drop 11).take 6 = ["למעוטי", "איסורי", "הנאה", "ולא", "דבר", "שבמנין:"]) ∧
    (included2118 c b ≠ b ↔ b = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.TwoIndependentMixtureExclusions
