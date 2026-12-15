import VerifiedTalmud.Catalog
/-! 66a:5. Assume each identified opening is accepted for its own separately formulated vow. Track the two beneficiaries in order as distinct subjects of the repeated formula. -/
namespace Talmud.RepeatingTheOfferingFormulaForEachPerson
open Catalog

def words : List String := ["שאני", "נהנה", "לזה", "קרבן", "ולזה", "קרבן", "צריכין", "פתח", "לכל", "אחד", "ואחד"]

abbrev released (first second : Bool) := (first, second)
abbrev complete (a b : Bool) := released a b = (true,true)

theorem textualCase (b : Bool) :
    ((words.drop 2).take 9 = ["לזה", "קרבן", "ולזה", "קרבן", "צריכין", "פתח", "לכל", "אחד", "ואחד"]) ∧
    (complete true b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 6).take 5 = ["צריכין", "פתח", "לכל", "אחד", "ואחד"]) ∧
    ((released true b).2 = (released false b).2 ∧ (released true b).1 ≠ (released false b).1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RepeatingTheOfferingFormulaForEachPerson
