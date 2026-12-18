import VerifiedTalmud.Catalog
/-! 118a:2. Restrict the model to loans and deposits originating in a settlement. Test only the objection about place. The stipulation covers return in the wilderness. It does not alter the result of the location test within the settlement. -/
namespace Talmud.ReturningASettlementLoanInTheWilderness
open Catalog

def words : List String := ["מתני׳", "הגוזל", "את", "חבירו", "או", "שהלוה", "הימנו", "או", "שהפקיד", "לו", "בישוב", "לא", "יחזיר", "לו", "במדבר", "על", "מנת", "לצאת", "במדבר", "יחזיר", "לו", "במדבר:"]

abbrev return1384 (condition desert : Bool) := !desert || condition

theorem textualCase (d : Bool) :
    ((words.drop 5).take 10 = ["שהלוה", "הימנו", "או", "שהפקיד", "לו", "בישוב", "לא", "יחזיר", "לו", "במדבר"]) ∧
    (return1384 false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 15).take 7 = ["על", "מנת", "לצאת", "במדבר", "יחזיר", "לו", "במדבר:"]) ∧
    (return1384 true d ≠ return1384 false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ReturningASettlementLoanInTheWilderness
