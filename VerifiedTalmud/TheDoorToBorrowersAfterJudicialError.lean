import VerifiedTalmud.Catalog
/-! 32b:1. The question continues 32a:17. Under the objection a lender faces an unrepaired loss only when there is a judicial error and no compensation. Model that risk separately from the earlier relaxation of inquiry. For a judgment in error, measure only the amount left uncovered after compensation. The argument assumes that exposure can discourage lending. -/
namespace Talmud.TheDoorToBorrowersAfterJudicialError
open Catalog

def words : List String := ["טעו", "לא", "ישלמו", "כל", "שכן", "שתנעול", "דלת", "בפני", "לווין"]

abbrev exposed1709 (error repaid : Bool) := error && !repaid
abbrev recovery1709 (principal paid : Nat) := principal - paid

theorem textualCase (e : Bool) :
    ((words.drop 0).take 3 = ["טעו", "לא", "ישלמו"] ∧
     (words.drop 3).take 6 = ["כל", "שכן", "שתנעול", "דלת", "בפני", "לווין"]) ∧
    (exposed1709 e false ≠ exposed1709 e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n p : Nat) :
    ((words.drop 0).take 3 = ["טעו", "לא", "ישלמו"]) ∧
    (0 < recovery1709 n p ↔ p < n) := by
  refine ⟨by decide, ?_⟩
  unfold recovery1709
  omega

end Talmud.TheDoorToBorrowersAfterJudicialError
